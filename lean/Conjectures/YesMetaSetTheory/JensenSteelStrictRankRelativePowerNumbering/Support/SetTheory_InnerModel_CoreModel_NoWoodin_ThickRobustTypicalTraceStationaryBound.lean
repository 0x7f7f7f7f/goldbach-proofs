import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickHullGapHullPropertyTrace
import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickHullGapSkolemWitness
import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickRobustBackgroundPowerBounds
import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickRobustStationaryLowTrace

/-! # Lemma 4.31, S3 to S4

The producer restricts the uniform raw Skolem query family to the actual
bounded Def trace, packages the result as a subset of one internal product,
and constructs the colour map by replacement.  The cardinal consumer codes
these colours by their cardinal representative and applies the existing
stationary normal-function theorem.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal Ideal

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)

set_predicate Js_robust_swap_d / js_robust_swap_m (A B z w) in M :=
  ⟪∃ a ∈ A, ∃ b ∈ B, kpair0_sat_l(z,a,b) ∧ kpair0_sat_l(w,b,a)⟫

theoremₛ js_robust_cartesian_swap_l
    {A B productAB productBA : M.Domain}
    (hAB : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) productAB A B)
    (hBA : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) productBA B A) :
    ∃ swap, M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) swap productAB productBA := by
  obtainₛ swap, fn, law :=
    ⟪input ∈ productAB ↦ output ∈ productBA |
      Js_robust_swap_d(A, B, input, output)⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  case total =>
    intro input hInput
    obtain_dep ⟨a, ha, b, hb, code⟩ := (hAB input).mp hInput
    obtain ⟨output, encoded⟩ := (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).total b a
    exact ⟨output, a, ha, b, hb, code, encoded⟩
  case unique =>
    intro input _ output output' hOutput hOutput'
    obtain_dep ⟨a, _, b, _, code, out⟩ := hOutput
    obtain_dep ⟨a', _, b', _, code', out'⟩ := hOutput'
    obtain ⟨rfl, rfl⟩ := (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).injective code code'
    exact (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).unique out out'
  case bound =>
    intro _ output _ spec
    obtain_dep ⟨a, ha, b, hb, _, out⟩ := spec
    exact (hBA output).mpr ⟨b, hb, a, ha, out⟩
  refine ⟨swap, ⟨⟨fn, ?_⟩, ?_⟩⟩
  · intro first second output hFirst hSecond
    obtain_dep ⟨_, a, _, b, _, code, out⟩ := (law first output).mp hFirst
    obtain_dep ⟨_, a', _, b', _, code', out'⟩ := (law second output).mp hSecond
    obtain ⟨rfl, rfl⟩ := (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).injective out out'
    exact (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).unique code code'
  · intro output hOutput
    obtain_dep ⟨b, hb, a, ha, out⟩ := (hBA output).mp hOutput
    obtain ⟨input, code⟩ := (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).total a b
    have hInput := (hAB input).mpr ⟨a, ha, b, hb, code⟩
    exact ⟨input, hInput, (law input output).mpr ⟨hInput, a, ha, b, hb, code, out⟩⟩

theoremₛ js_robust_typical_base_cardinal_small_l
    {ω τ β D enum pairSpace base : M.Domain}
    (hω : M.IsOmega ω) (hτ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ) (ωτ : M.mem ω τ)
    (hβ : M.IsOrdinal β) (βτ : M.mem β τ)
    (hEnum : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) enum β D)
    (hPair : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) pairSpace D D)
    (hBase : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) base ω pairSpace) :
    ∃ α, M.mem α τ ∧ M.IsCardinalOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) α base := by
  obtainₛ bound, readBound := ⟪β ∪ ω⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  have βbound : M.MemberSubset β bound := fun x hx => (readBound x).mpr (Or.inl hx)
  have ωbound : M.MemberSubset ω bound := fun x hx => (readBound x).mpr (Or.inr hx)
  have hωOrdinal : M.IsOrdinal ω := hω.isOrdinal (ZF.modelsKP (ZFC.models_zf_l V))
  have boundτ : M.mem bound τ := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP (ZFC.models_zf_l V)) hβ hωOrdinal with same | smaller | larger
    · subst ω
      have eq := (ZFC.models_zf_l V).1.eq_of_same_members bound β fun x => (readBound x).trans
        ⟨fun h => h.elim id id, Or.inl⟩
      exact eq.symm ▸ βτ
    · have eq := (ZFC.models_zf_l V).1.eq_of_same_members bound ω fun x => (readBound x).trans
        ⟨fun h => h.elim (hωOrdinal.transitive β smaller x) id, Or.inr⟩
      exact eq.symm ▸ ωτ
    · have eq := (ZFC.models_zf_l V).1.eq_of_same_members bound β fun x => (readBound x).trans
        ⟨fun h => h.elim id (hβ.transitive ω larger x), Or.inl⟩
      exact eq.symm ▸ βτ
  obtain_dep ⟨δ,hδ⟩ := ZFC.cardinal_rep_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) V bound
  obtainₛ ωToBound, hωToBound := ⟪ω ↪ bound⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) via ωbound
  obtain_dep ⟨boundToδ, hBoundToδ⟩ := hδ.2.symm (ZFC.models_zf_l V) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  obtain_dep ⟨ωToδ, hωToδ⟩ :=
    ZF.exists_compositionInjection (ZFC.models_zf_l V) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) hωToBound hBoundToδ.1
  have hδInfinite : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω δ := ⟨hδ.1, ωToδ, hωToδ⟩
  obtain_dep ⟨δToBound, hδToBound⟩ := hδ.2
  have hδbound : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) δ bound := ⟨δToBound, hδToBound.1⟩
  obtainₛ boundToτ, hBoundToτ := ⟪bound ↪ τ⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) via hτ.isCardinal.1.transitive bound boundτ
  obtain_dep ⟨δToτ, hδToτ⟩ :=
    ZF.exists_compositionInjection (ZFC.models_zf_l V) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) hδToBound.1 hBoundToτ
  have δτ : M.mem δ τ := by
    rcases hδ.1.eq_or_mem_of_cardinalLessOrEqual (ZFC.models_zf_l V) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) hτ.isCardinal ⟨δToτ, hδToτ⟩ with hEq | hδτ
    · subst δ
      exact (ZF.cardinal_not_le_member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hδ.1 boundτ hδbound).elim
    · exact hδτ
  obtainₛ βToBound, hβToBound := ⟪β ↪ bound⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) via βbound
  obtain_dep ⟨βToδ, hβToδ⟩ :=
    ZF.exists_compositionInjection (ZFC.models_zf_l V) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) hβToBound hBoundToδ.1
  obtain_dep ⟨enumInverse, hEnumInverse⟩ := ZF.exists_inverseBijection (ZFC.models_zf_l V) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) hEnum
  obtain_dep ⟨DToδ, hDToδ⟩ :=
    ZF.exists_compositionInjection (ZFC.models_zf_l V) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) hEnumInverse.1 hβToδ
  obtainₛ δSquare, hδSquare := ⟪δ × δ⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  obtain_dep ⟨pairToSquare, hPairToSquare⟩ :=
    ZF.exists_cartesianProductInjection (ZFC.models_zf_l V) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) hPair hδSquare hDToδ hDToδ
  obtainₛ widePair, hWidePair := ⟪ω × δSquare⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  obtainₛ identityω, hIdentityω := ⟪idₛ(ω)⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  obtain_dep ⟨baseToWide, hBaseToWide⟩ :=
    ZF.exists_cartesianProductInjection (ZFC.models_zf_l V) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) hBase hWidePair hIdentityω.1 hPairToSquare
  obtainₛ swapped, hSwapped := ⟪δSquare × ω⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  obtain_dep ⟨swap, hSwap⟩ := js_robust_cartesian_swap_l V hWidePair hSwapped
  obtain_dep ⟨baseToSwapped, hBaseToSwapped⟩ :=
    ZF.exists_compositionInjection (ZFC.models_zf_l V) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) hBaseToWide hSwap.1
  have hωCardinal := ZF.omega_cardinal_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω
  obtain_dep ⟨left,right,square,hLeft,hRight,hSquare,hSquareCard⟩ :=
    ZF.infiniteCardinal_selfMultiplication (ZFC.models_zf_l V) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) hω hωCardinal hδInfinite
  obtain_dep ⟨δToLeft, hδToLeft⟩ := hLeft.2
  obtain_dep ⟨δToRight, hδToRight⟩ := hRight.2
  obtain_dep ⟨δSquareToSquare, hδSquareToSquare⟩ :=
    ZF.exists_cartesianProductInjection (ZFC.models_zf_l V) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) hδSquare hSquare hδToLeft.1 hδToRight.1
  obtain_dep ⟨squareToδ, hSquareToδ⟩ := hSquareCard.2.symm (ZFC.models_zf_l V) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  obtain_dep ⟨δSquareToδ, hδSquareToδ⟩ :=
    ZF.exists_compositionInjection (ZFC.models_zf_l V) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) hδSquareToSquare hSquareToδ.1
  obtain_dep ⟨omegaProduct, hOmegaProduct, hOmegaCard⟩ :=
    infinite_cardinal_multiplication_omega_l V hω hδInfinite
  obtain_dep ⟨swappedToOmega, hSwappedToOmega⟩ :=
    ZF.exists_cartesianProductInjection (ZFC.models_zf_l V) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) hSwapped hOmegaProduct hδSquareToδ hIdentityω.1
  obtain_dep ⟨omegaToδ, hOmegaToδ⟩ := hOmegaCard.2.symm (ZFC.models_zf_l V) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  obtain_dep ⟨swappedToδ, hSwappedToδ⟩ :=
    ZF.exists_compositionInjection (ZFC.models_zf_l V) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) hSwappedToOmega hOmegaToδ.1
  obtain_dep ⟨baseToδ, hBaseToδ⟩ :=
    ZF.exists_compositionInjection (ZFC.models_zf_l V) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) hBaseToSwapped hSwappedToδ
  obtain_dep ⟨α,hα⟩ := ZFC.cardinal_rep_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) V base
  obtain_dep ⟨αToBase, hαToBase⟩ := hα.2
  obtain_dep ⟨αToδ, hαToδ⟩ :=
    ZF.exists_compositionInjection (ZFC.models_zf_l V) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) hαToBase.1 hBaseToδ
  obtain_dep ⟨αToτ, hαToτ⟩ := ZF.exists_compositionInjection (ZFC.models_zf_l V) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) hαToδ hδToτ
  refine ⟨α, ?_, hα⟩
  rcases hα.1.eq_or_mem_of_cardinalLessOrEqual (ZFC.models_zf_l V) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) hτ.isCardinal ⟨αToτ,hαToτ⟩ with hEq | hατ
  · subst α
    exact (ZF.cardinal_not_le_member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hα.1 δτ ⟨αToδ,hαToδ⟩).elim
  · exact hατ

theoremₛ js_robust_typical_pool_power_bound_l
    {τ Ω α base pool two twoSet zero one : M.Domain}
    (hατ : M.mem α τ) (hα : M.IsCardinalOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) α base)
    (hPool : M.IsPowerSetOf pool base)
    (hTwo : M.IsCardinalOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) two twoSet)
    (hTwoValues : ∀ value, M.mem value twoSet ↔ value = zero ∨ value = one)
    (hZeroOne : zero ≠ one)
    (smallPowers : ∀ γ, M.mem γ τ → ∃ δ, M.mem δ Ω ∧
      ∀ power, M.IsPowerSetOf power γ → M.IsCardinalOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) δ power) :
    ∃ colorCard, M.mem colorCard Ω ∧ M.IsCardinalOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) colorCard pool ∧
      M.IsCardinalExponentiation (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) colorCard two α := by
  obtainₛ power, hPower := ⟪𝒫(α)⟫ via (ZFC.models_zf_l V)
  obtain_dep ⟨colorCard, hColorSmall, hPowerCardinal⟩ := smallPowers α hατ
  have hαSelf : M.IsCardinalOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) α α :=
    ⟨hα.1, Structure.Equinumerous.refl (ZFC.models_zf_l V) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) α⟩
  have hColorPower := twoExponentiation_of_powerSet_l V hPower hαSelf
    (hPowerCardinal power hPower) hTwo hTwoValues hZeroOne
  have hColorPool := ZF.twoExponentiation_isCardinalOf_powerSet (ZFC.models_zf_l V) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) hPool hα
    hTwo hTwoValues hZeroOne hColorPower
  exact ⟨colorCard, hColorSmall, hColorPool, hColorPower⟩

def Js_robust_raw_skolem_query_d
    (ω S T K terms params rawQueries ν q : M.Domain) : Prop :=
  ∀ n p θ μ, (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).Codes p θ μ →
    (M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) n p q ↔
      ∃ term d w,
        Rd_entry_d n term terms ∧
        Rd_entry_d ν w params ∧
        Rd_entry_d n d w ∧
        Js_gap_term_value_d V ω T K term μ d θ)

section RestrictionPredicate

variable {𝒞 : OrderedPairConvention} (pairInterpretation : 𝒞.Interpretation M)

set_predicate Js_robust_typical_restriction_d / js_robust_typical_restriction_m[𝒞]
    (base rawQueries ν R) in M using pairInterpretation :=
  ⟪∀ z, z ∈ R ↔ z ∈ base ∧
    ∃ q, rd_entry0_sat_l(ν,q,rawQueries) ∧ z ∈ q⟫

end RestrictionPredicate

theoremₛ js_robust_typical_colour_producer_l
    {ω S T K terms params Qparams rawQueries rawPool pairSpace base pool : M.Domain}
    (hTerms : Fn0_d ω T terms) (hParams : Fn0_d S Qparams params)
    (hQueries : Fn0_d S rawPool rawQueries)
    (hBase : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) base ω pairSpace)
    (hPool : M.IsPowerSetOf pool base)
    (hQuerySpec : ∀ ν q, M.mem ν S → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ν q rawQueries →
      Js_robust_raw_skolem_query_d V ω S T K terms params rawQueries ν q) :
    ∃ colours, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) colours S pool ∧ Fn0_d S pool colours ∧
      (∀ ν R, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ν R colours ↔
        M.mem ν S ∧ Js_robust_typical_restriction_d base rawQueries ν R) := by
  have point : ∀ ν, M.mem ν S → ∃ R, M.mem R pool ∧
      Js_robust_typical_restriction_d base rawQueries ν R := by
    intro ν hν
    obtain_dep ⟨q,hq,hrow⟩ := hQueries.2.1 ν hν
    obtainₛ R, readR := ⟪z ∈ base | z ∈ q⟫ via (ZFC.models_zf_l V)
    have hRpool : M.mem R pool := (hPool R).mpr (fun z hz => ((readR z).mp hz).1)
    refine ⟨R, hRpool, ?_⟩
    intro z
    constructor
    · intro hz
      have hz' := (readR z).mp hz
      exact ⟨hz'.1, q, hrow, hz'.2⟩
    · rintro ⟨hz,q',hrow',hzq'⟩
      have hq'eq : q' = q := (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) hQueries).1.2 ν q' q hrow' hrow
      subst q'
      exact (readR z).mpr ⟨hz,hzq'⟩
  obtainₛ colours, colourFn, readColours :=
    ⟪ν ∈ S ↦ R ∈ pool | Js_robust_typical_restriction_d(base,rawQueries,ν,R)⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  case unique =>
    intro ν _ R R' hR hR'
    apply (ZFC.models_zf_l V).1.eq_of_same_members R R'
    intro z
    constructor
    · intro hz
      obtain_dep ⟨hzbase,q,hq,hzq⟩ := (hR z).mp hz
      exact (hR' z).mpr ⟨hzbase,q,hq,hzq⟩
    · intro hz
      obtain_dep ⟨hzbase,q,hq,hzq⟩ := (hR' z).mp hz
      exact (hR z).mpr ⟨hzbase,q,hq,hzq⟩
  case bound =>
    intro ν R hν hR
    exact (hPool R).mpr (fun z hz => ((hR z).mp hz).1)
  exact ⟨colours, colourFn, fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l V)) colourFn, readColours⟩

theoremₛ js_robust_typical_colour_exact_readback_l
    {ω S T K terms params rawQueries base D pairSpace colours ν R n p θ μ : M.Domain}
    (hTerms : Fn0_d ω T terms)
    (hPair : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) pairSpace D D)
    (hBase : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) base ω pairSpace)
    (hColourRead : ∀ ν R, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ν R colours ↔
      M.mem ν S ∧ Js_robust_typical_restriction_d base rawQueries ν R)
    (hQuerySpec : ∀ ν q, M.mem ν S → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ν q rawQueries →
      Js_robust_raw_skolem_query_d V ω S T K terms params rawQueries ν q)
    (hνR : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ν R colours)
    (hpθμ : (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).Codes p θ μ) :
    (M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) n p R ↔
      M.mem θ D ∧ M.mem μ D ∧
      ∃ term d w q,
        Rd_entry_d ν q rawQueries ∧
        Rd_entry_d n term terms ∧
        Rd_entry_d ν w params ∧
        Rd_entry_d n d w ∧
        Js_gap_term_value_d V ω T K term μ d θ) := by
  have hνdata := (hColourRead ν R).mp hνR
  have hRestrict := hνdata.2
  obtain_dep ⟨z,hz⟩ := (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).total n p
  have hzR : M.mem z R ↔ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) n p R := by
    exact ⟨fun hm => ⟨z, hz, hm⟩, fun ⟨other, code, hm⟩ =>
      (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).unique code hz ▸ hm⟩
  constructor
  · intro hnp
    have hzmem := hzR.mpr hnp
    obtain_dep ⟨hzbase,q,hq,hzq⟩ := (hRestrict z).mp hzmem
    obtain_dep ⟨n',hn',p',hp',hzn'p'⟩ := (hBase z).mp hzbase
    have hnEq : n' = n := ((kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).injective hzn'p' hz).1
    have hpEq : p' = p := ((kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).injective hzn'p' hz).2
    subst n'
    subst p'
    obtain_dep ⟨θ',hθ',μ',hμ',hpθ'μ'⟩ := (hPair p).mp hp'
    have hθEq : θ' = θ := ((kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).injective hpθ'μ' hpθμ).1
    have hμEq : μ' = μ := ((kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).injective hpθ'μ' hpθμ).2
    subst θ'
    subst μ'
    have hnpq : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) n p q := ⟨z, hz, hzq⟩
    obtain_dep ⟨term, d, w, hterm, hw, hd, hvalue⟩ :=
      (hQuerySpec ν q hνdata.1 hq n p θ μ hpθμ).mp hnpq
    exact ⟨hθ', hμ', term, d, w, q, hq, hterm, hw, hd, hvalue⟩
  · rintro ⟨hθ,hμ,term,d,w,q,hq,hterm,hw,hd,hvalue⟩
    have hnω : M.mem n ω := (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) hTerms).input_mem_of_pairMember hterm
    have hp : M.mem p pairSpace := (hPair p).mpr ⟨θ,hθ,μ,hμ,hpθμ⟩
    have hzbase : M.mem z base := (hBase z).mpr ⟨n,hnω,p,hp,hz⟩
    have hnpq : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) n p q :=
      (hQuerySpec ν q hνdata.1 hq n p θ μ hpθμ).mpr ⟨term,d,w,hterm,hw,hd,hvalue⟩
    obtain_dep ⟨other, code, hm⟩ := hnpq
    have hzq : M.mem z q := (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).unique code hz ▸ hm
    exact hzR.mp ((hRestrict z).mpr ⟨hzbase,q,hq,hzq⟩)

theoremₛ js_robust_stationary_same_colour_l
    {ω Ω S pool colorCard colours : M.Domain}
    (hω : M.IsOmega ω) (ωΩ : M.mem ω Ω)
    (hΩ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω)
    (hS : Oc_stationary_d Ω S)
    (hColorCard : M.IsCardinalOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) colorCard pool)
    (hColorSmall : M.mem colorCard Ω)
    (hColours : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) colours S pool) :
    ∃ R S₄, M.mem R pool ∧ Oc_stationary_d Ω S₄ ∧ M.MemberSubset S₄ S ∧
      ∀ ν, M.mem ν S₄ → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ν R colours := by
  obtain_dep ⟨C, hC, readC⟩ := oc_tail_club_l (ZF.modelsKP (ZFC.models_zf_l V)) hΩ.isLimitOrdinal hColorSmall
  obtainₛ T, readT := ⟪ν ∈ S | ν ∈ C⟫ via (ZFC.models_zf_l V)
  have hT : Oc_stationary_d Ω T := by
    refine ⟨fun ν hν => hS.1 ν ((readT ν).mp hν).1, fun E hE => ?_⟩
    obtain_dep ⟨H, hH, both⟩ := oc_inter_club_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω ωΩ hΩ hC hE
    obtain_dep ⟨ν, hνS, hνH⟩ := hS.2 H hH
    exact ⟨ν, (readT ν).mpr ⟨hνS, ((both ν).mp hνH).1⟩, ((both ν).mp hνH).2⟩
  obtain_dep ⟨decode, hDecode⟩ := hColorCard.2
  obtain_dep ⟨encode, hEncode, inverse⟩ := ZF.exists_inverseBijectionWithPairs (ZFC.models_zf_l V) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) hDecode
  obtainₛ coded, hCoded, readCoded :=
    ⟪ν ∈ T ↦ code ∈ Ω | ∃ R, rd_entry0_sat_l(ν,R,colours) ∧
      rd_entry0_sat_l(R,code,encode)⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  case total =>
    intro ν hν
    obtain_dep ⟨R, hR, row⟩ := hColours.2.2 ν ((readT ν).mp hν).1
    obtain_dep ⟨code, _, entry⟩ := hEncode.1.1.2.2 R hR
    exact ⟨code, R, row, entry⟩
  case unique =>
    intro ν _ c d hc hd
    obtain_dep ⟨R, first, Rcode⟩ := hc
    obtain_dep ⟨P, second, Pcode⟩ := hd
    have eq := hColours.1.2 ν R P first second
    subst P
    exact hEncode.1.1.1.2 R c d Rcode Pcode
  case bound =>
    intro _ code _ spec
    obtain_dep ⟨R, _, entry⟩ := spec
    exact hΩ.isCardinal.1.transitive colorCard hColorSmall code
      (hEncode.1.1.output_mem_of_pairMember entry)
  have regressive : ∀ ν code, M.mem ν T → Rd_entry_d ν code coded → M.mem code ν := by
    intro ν code hν row
    obtain_dep ⟨_, R, _, entry⟩ := (readCoded ν code).mp row
    have hνC := ((readT ν).mp hν).2
    exact (hΩ.isCardinal.1.mem (hT.1 ν hν)).transitive colorCard ((readC ν).mp hνC).2
      code (hEncode.1.1.output_mem_of_pairMember entry)
  obtain_dep ⟨J, hJ⟩ := ns_ideal_exists_l (ZFC.models_zf_l V) Ω
  obtain_dep ⟨code, fibre, _, hfibre, readFibre⟩ :=
    ns_normal_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) V hω ωΩ hΩ hJ T coded
      ((ns_pos_iff_stationary_l hJ T).mpr hT) (fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l V)) hCoded) regressive
  have stationary := (ns_pos_iff_stationary_l hJ fibre).mp hfibre
  obtain_dep ⟨ν, hν, _⟩ := stationary.2 Ω (oc_self_club_l hΩ.isLimitOrdinal)
  obtain_dep ⟨_, R, _, encodeR⟩ := (readCoded ν code).mp ((readFibre ν).mp hν).2
  have Rpool := hEncode.1.1.input_mem_of_pairMember encodeR
  refine ⟨R, fibre, Rpool, stationary,
    fun point hp => ((readT point).mp ((readFibre point).mp hp).1).1, ?_⟩
  intro point hp
  obtain_dep ⟨_, P, original, encodeP⟩ := (readCoded point code).mp ((readFibre point).mp hp).2
  have eq := hDecode.1.1.1.2 code P R ((inverse P code).mp encodeP) ((inverse R code).mp encodeR)
  exact eq ▸ original

theoremₛ js_robust_typical_trace_stationary_bound_l
    {ω Ω τ β S D Q X U T K terms params Qparams rawQueries ordinalPair rawBase rawPool enum
      two twoSet zero one : M.Domain}
    (hω : M.IsOmega ω) (hΩ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω) (ωΩ : M.mem ω Ω)
    (hτ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ) (ωτ : M.mem ω τ)
    (hβ : M.IsOrdinal β) (βτ : M.mem β τ)
    (hD : ∀ x, M.mem x D ↔ M.mem x Ω ∧ M.mem x Q)
    (defSpec : ∀ x, M.mem x Q ↔ Js_thick_def_member_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K U x)
    (hEnum : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) enum β D)
    (hTerms : Fn0_d ω T terms) (hParams : Fn0_d S Qparams params)
    (hOrdinalPair : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ordinalPair Ω Ω)
    (hRawBase : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) rawBase ω ordinalPair)
    (hRawPool : M.IsPowerSetOf rawPool rawBase)
    (hQueries : Fn0_d S rawPool rawQueries)
    (hQuerySpec : ∀ ν q, M.mem ν S → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ν q rawQueries →
      Js_robust_raw_skolem_query_d V ω S T K terms params rawQueries ν q)
    (hTwo : M.IsCardinalOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) two twoSet)
    (hTwoValues : ∀ value, M.mem value twoSet ↔ value = zero ∨ value = one)
    (hZeroOne : zero ≠ one)
    (smallPowers : ∀ γ, M.mem γ τ → ∃ δ, M.mem δ Ω ∧
      ∀ power, M.IsPowerSetOf power γ → M.IsCardinalOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) δ power)
    (hS : Oc_stationary_d Ω S) :
    ∃ pairSpace base pool colours colorCard α S₄ R,
      (∀ x, M.mem x D ↔ M.mem x Ω ∧ Js_thick_def_member_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K U x) ∧
      M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ordinalPair Ω Ω ∧
      M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) rawBase ω ordinalPair ∧
      M.IsPowerSetOf rawPool rawBase ∧
      M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) pairSpace D D ∧
      M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) base ω pairSpace ∧
      M.IsPowerSetOf pool base ∧
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) colours S pool ∧ Fn0_d S pool colours ∧
      (∀ ν R, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ν R colours ↔
        M.mem ν S ∧ Js_robust_typical_restriction_d base rawQueries ν R) ∧
      (∀ ν R n p θ μ, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ν R colours → (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).Codes p θ μ →
        (M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) n p R ↔
          M.mem θ D ∧ M.mem μ D ∧
          ∃ term d w q,
            Rd_entry_d ν q rawQueries ∧
            Rd_entry_d n term terms ∧
            Rd_entry_d ν w params ∧
            Rd_entry_d n d w ∧
            Js_gap_term_value_d V ω T K term μ d θ)) ∧
      M.mem α τ ∧ M.IsCardinalOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) α base ∧
      M.mem colorCard Ω ∧ M.IsCardinalOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) colorCard pool ∧
      M.IsCardinalExponentiation (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) colorCard two α ∧
      Oc_stationary_d Ω S₄ ∧ M.MemberSubset S₄ S ∧ M.mem R pool ∧
      ∀ ν, M.mem ν S₄ → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ν R colours := by
  obtainₛ pairSpace, hPair := ⟪D × D⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  obtainₛ base, hBase := ⟪ω × pairSpace⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  obtainₛ pool, hPool := ⟪𝒫(base)⟫ via (ZFC.models_zf_l V)
  obtain_dep ⟨colours,hColours,hColoursFn,hColourRead⟩ :=
    js_robust_typical_colour_producer_l V hTerms hParams hQueries hBase hPool hQuerySpec
  obtain_dep ⟨α,hατ,hα⟩ :=
    js_robust_typical_base_cardinal_small_l V hω hτ ωτ hβ βτ hEnum hPair hBase
  obtain_dep ⟨colorCard,hColorSmall,hColorCard,hColorPower⟩ :=
    js_robust_typical_pool_power_bound_l V hατ hα hPool hTwo hTwoValues hZeroOne smallPowers
  obtain_dep ⟨R,S₄,hR,hS₄,hS₄S,hConstant⟩ :=
    js_robust_stationary_same_colour_l V hω ωΩ hΩ hS hColorCard hColorSmall hColours
  refine ⟨pairSpace,base,pool,colours,colorCard,α,S₄,R,?_,hOrdinalPair,hRawBase,hRawPool,
    hPair,hBase,hPool,hColours,hColoursFn,
    hColourRead,?_,hατ,hα,hColorSmall,hColorCard,hColorPower,hS₄,hS₄S,hR,hConstant⟩
  · intro x
    exact (hD x).trans (and_congr_right (fun _ => defSpec x))
  · intro ν R' n p θ μ hνR' hpθμ
    exact js_robust_typical_colour_exact_readback_l V hTerms hPair hBase hColourRead hQuerySpec
      hνR' hpθμ

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
