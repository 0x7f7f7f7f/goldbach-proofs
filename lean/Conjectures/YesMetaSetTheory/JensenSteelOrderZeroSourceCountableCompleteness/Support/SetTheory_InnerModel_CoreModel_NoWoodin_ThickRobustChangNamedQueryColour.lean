import YesMetaZFC.Model.SetTheory.Internal.UniformizationSource
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroSourceCountableCompleteness.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickRobustChangSatTheoryTransport
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroSourceCountableCompleteness.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickRobustTypicalTraceStationaryBound

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Ideal

universe u

variable {M : Structure.{u}}

section ColourPredicates

variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

noncomputable def Jrw_chang_named_query_formula_certificate_d
    (ω X base c U z : M.Domain) : Prop :=
  ∃ (p : Nat) (φ : UnarySchema p) (ρ : Env M p),
    Formula.IsDelta0 φ.code.erase ∧
    (∀ i, M.mem (ρ.bound i) X) ∧
    ∀ q, M.mem q base → ∀ a f, I.Codes q a f →
      (φ.denote ρ q ↔ Jrw_chang_named_query_d I ω c U z a f)

noncomputable def Jrw_chang_named_query_colour_d
    (ω c U z base R : M.Domain) : Prop :=
  ∀ q, M.mem q R ↔ M.mem q base ∧
    ∃ a f, I.Codes q a f ∧ Jrw_chang_named_query_d I ω c U z a f

noncomputable def Jrw_chang_named_query_colour_at_d
    (ω levels sets enums base ν R : M.Domain) : Prop :=
  ∃ c U z,
    Rd_entry_d ν c levels ∧ Rd_entry_d ν U sets ∧ Rd_entry_d ν z enums ∧
    Fn0_d ω U z ∧ Jrw_chang_named_query_colour_d I ω c U z base R

noncomputable def Jrw_chang_named_query_colour_syntax_d
    (ω X S levels sets enums base pool : M.Domain) : Prop :=
  (∀ ν c U z, M.mem ν S →
    Rd_entry_d ν c levels → Rd_entry_d ν U sets → Rd_entry_d ν z enums →
    Fn0_d ω U z → Jrw_chang_named_query_formula_certificate_d I ω X base c U z) ∧
  ∃ (p : Nat) (χ : BinarySchema p) (η : Env M p),
    ∀ ν R, χ.denote η ν R ↔
      M.mem ν S ∧ M.mem R pool ∧
      Jrw_chang_named_query_colour_at_d I ω levels sets enums base ν R

end ColourPredicates

section ZFC

variable (V : M.Models ZFC)

theoremₛ jrw_chang_internal_real_codes_l (ω : M.Domain) :
    ∃ reals, M.IsFunctionSpace (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) reals ω ω ∧
      ∀ f, M.mem f reals ↔ Fn0_d ω ω f := by
  obtain_dep ⟨reals, hreals⟩ := ZF.exists_functionSpace (ZFC.models_zf_l V) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω ω
  refine ⟨reals, hreals, ?_⟩
  intro f
  exact (hreals f).trans ⟨fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l V)), fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V))⟩

theoremₛ jrw_chang_named_query_base_pool_l (A reals : M.Domain) :
    ∃ base pool, M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) base A reals ∧ M.IsPowerSetOf pool base := by
  obtainₛ base, hBase := ⟪A × reals⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  obtainₛ pool, hPool := ⟪𝒫(base)⟫ via (ZFC.models_zf_l V)
  exact ⟨base, pool, hBase, hPool⟩

theoremₛ jrw_chang_named_query_colour_producer_l
    {ω source X Src S C Q E A reals base pool levels sets enums : M.Domain}
    (hω : M.IsOmega ω) (hX : M.TransitiveSet X)
    (hm : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X Src) (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X Src)
    (hBaseX : M.mem base X)
    (hBase : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) base A reals)
    (hPool : M.IsPowerSetOf pool base)
    (hLevels : Fn0_d S C levels) (hSets : Fn0_d S Q sets)
    (hEnums : Fn0_d S E enums)
    (hEnumSpec : ∀ ν U z, M.mem ν S → Rd_entry_d ν U sets →
      Rd_entry_d ν z enums → Fn0_d ω U z)
    (hSyntax : Jrw_chang_named_query_colour_syntax_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X S levels sets enums base pool) :
    ∃ colours, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) colours S pool ∧ Fn0_d S pool colours ∧
      (∀ ν R, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ν R colours ↔
        M.mem ν S ∧ Jrw_chang_named_query_colour_at_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω levels sets enums base ν R) := by
  obtain_dep ⟨hQueryFormula, p, χ, η, hχ⟩ := hSyntax
  have total : ∀ ν, M.mem ν S → ∃ R, M.mem R pool ∧ χ.denote η ν R := by
    intro ν hν
    obtain_dep ⟨c, _hc, hrowc⟩ := hLevels.2.1 ν hν
    obtain_dep ⟨U, _hU, hrowU⟩ := hSets.2.1 ν hν
    obtain_dep ⟨z, _hz, hrowz⟩ := hEnums.2.1 ν hν
    have hzfn := hEnumSpec ν U z hν hrowU hrowz
    obtain_dep ⟨p, φ, ρ, hδ, hρ, hread⟩ :=
      hQueryFormula ν c U z hν hrowc hrowU hrowz hzfn
    obtain_dep ⟨Q, _hQ, spec⟩ :=
      sc_separate_source_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω hX hm theory φ hδ ρ hρ hBaseX
    have hQpool : M.mem Q pool :=
      (hPool Q).mpr fun q hq => ((spec q).mp hq).1
    have hQcolour : Jrw_chang_named_query_colour_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω c U z base Q := by
      intro q
      constructor
      · intro hq
        have hqdata := (spec q).mp hq
        obtain_dep ⟨a, _ha, f, _hf, hcode⟩ := (hBase q).mp hqdata.1
        exact ⟨hqdata.1, a, f, hcode,
          (hread q hqdata.1 a f hcode).mp hqdata.2⟩
      · rintro ⟨hqbase, a, f, hcode, hquery⟩
        exact (spec q).mpr ⟨hqbase, (hread q hqbase a f hcode).mpr hquery⟩
    have hAt : Jrw_chang_named_query_colour_at_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω levels sets enums base ν Q :=
      ⟨c, U, z, hrowc, hrowU, hrowz, hzfn, hQcolour⟩
    exact ⟨Q, hQpool, (hχ ν Q).mpr ⟨hν, hQpool, hAt⟩⟩
  obtain_dep ⟨colours, hColours, hColourSat⟩ :=
    ZFC.uniformize_formula_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) V χ η total
  have colourAtUnique : ∀ ν R R',
      Jrw_chang_named_query_colour_at_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω levels sets enums base ν R →
      Jrw_chang_named_query_colour_at_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω levels sets enums base ν R' →
      R = R' := by
    intro ν R R' hR hR'
    obtain_dep ⟨c, U, z, hc, hU, hz, _hzfn, hspec⟩ := hR
    obtain_dep ⟨c', U', z', hc', hU', hz', _hzfn', hspec'⟩ := hR'
    have hcEq : c' = c := (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) hLevels).1.2 ν c' c hc' hc
    subst c'
    have hUEq : U' = U := (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) hSets).1.2 ν U' U hU' hU
    subst U'
    have hzEq : z' = z := (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) hEnums).1.2 ν z' z hz' hz
    subst z'
    exact (ZFC.models_zf_l V).1.eq_of_same_members R R' fun q => (hspec q).trans (hspec' q).symm
  have hColourRead : ∀ ν R, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ν R colours ↔
      M.mem ν S ∧ Jrw_chang_named_query_colour_at_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω levels sets enums base ν R := by
    intro ν R
    constructor
    · intro hpair
      have hdata := (hχ ν R).mp (hColourSat ν R hpair)
      exact ⟨hdata.1, hdata.2.2⟩
    · rintro ⟨hν, hAt⟩
      obtain_dep ⟨R', _, hR'⟩ := hColours.2.2 ν hν
      have hAt' := ((hχ ν R').mp (hColourSat ν R' hR')).2.2
      have hEq : R' = R := colourAtUnique ν R' R hAt' hAt
      exact hEq ▸ hR'
  exact ⟨colours, hColours, fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l V)) hColours, hColourRead⟩

theoremₛ jrw_chang_named_query_stationary_colour_l
    {ω source X Src Ω τ S C Q E A reals base pool levels sets enums
      α two twoSet zero one : M.Domain}
    (hω : M.IsOmega ω) (hΩ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω) (ωΩ : M.mem ω Ω)
    (hS : Oc_stationary_d Ω S)
    (hα : M.IsCardinalOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) α base) (hατ : M.mem α τ)
    (hPool : M.IsPowerSetOf pool base)
    (hTwo : M.IsCardinalOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) two twoSet)
    (hTwoValues : ∀ value, M.mem value twoSet ↔ value = zero ∨ value = one)
    (hZeroOne : zero ≠ one)
    (smallPowers : ∀ γ, M.mem γ τ → ∃ δ, M.mem δ Ω ∧
      ∀ power, M.IsPowerSetOf power γ → M.IsCardinalOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) δ power)
    (hX : M.TransitiveSet X) (hm : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X Src)
    (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X Src) (hBaseX : M.mem base X)
    (hBase : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) base A reals)
    (hLevels : Fn0_d S C levels) (hSets : Fn0_d S Q sets)
    (hEnums : Fn0_d S E enums)
    (hEnumSpec : ∀ ν U z, M.mem ν S → Rd_entry_d ν U sets →
      Rd_entry_d ν z enums → Fn0_d ω U z)
    (hSyntax : Jrw_chang_named_query_colour_syntax_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X S levels sets enums base pool) :
    ∃ colours colorCard S₄ R,
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) colours S pool ∧ Fn0_d S pool colours ∧
      (∀ ν R, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ν R colours ↔
        M.mem ν S ∧ Jrw_chang_named_query_colour_at_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω levels sets enums base ν R) ∧
      M.mem colorCard Ω ∧ M.IsCardinalOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) colorCard pool ∧
      M.IsCardinalExponentiation (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) colorCard two α ∧
      Oc_stationary_d Ω S₄ ∧ M.MemberSubset S₄ S ∧ M.mem R pool ∧
      ∀ ν, M.mem ν S₄ → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ν R colours := by
  obtain_dep ⟨colours, hColours, hColoursFn, hColourRead⟩ :=
    jrw_chang_named_query_colour_producer_l V hω hX hm theory hBaseX hBase hPool
      hLevels hSets hEnums hEnumSpec hSyntax
  obtain_dep ⟨colorCard, hColorSmall, hColorCard, hColorPower⟩ :=
    js_robust_typical_pool_power_bound_l V hατ hα hPool hTwo hTwoValues hZeroOne smallPowers
  obtain_dep ⟨R, S₄, hR, hS₄, hS₄S, hConstant⟩ :=
    js_robust_stationary_same_colour_l V hω ωΩ hΩ hS hColorCard hColorSmall hColours
  exact ⟨colours, colorCard, S₄, R, hColours, hColoursFn, hColourRead,
    hColorSmall, hColorCard, hColorPower, hS₄, hS₄S, hR, hConstant⟩

theoremₛ jrw_chang_named_colour_at_read_l
    {ω S C Q E base levels sets enums ν R c U z : M.Domain}
    (hLevels : Fn0_d S C levels) (hSets : Fn0_d S Q sets)
    (hEnums : Fn0_d S E enums)
    (hAt : Jrw_chang_named_query_colour_at_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω levels sets enums base ν R)
    (hc : Rd_entry_d ν c levels) (hU : Rd_entry_d ν U sets)
    (hz : Rd_entry_d ν z enums) :
    Jrw_chang_named_query_colour_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω c U z base R := by
  obtain_dep ⟨c', U', z', hc', hU', hz', _hzfn, hspec⟩ := hAt
  have hcEq : c' = c := (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) hLevels).1.2 ν c' c hc' hc
  subst c'
  have hUEq : U' = U := (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) hSets).1.2 ν U' U hU' hU
  subst U'
  have hzEq : z' = z := (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) hEnums).1.2 ν z' z hz' hz
  subst z'
  exact hspec

theoremₛ jrw_chang_named_query_colour_transfer_l
    {ω A reals base R c U z c' U' z' a f : M.Domain}
    (hReals : ∀ f, M.mem f reals ↔ Fn0_d ω ω f)
    (hBase : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) base A reals)
    (hR : Jrw_chang_named_query_colour_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω c U z base R)
    (hR' : Jrw_chang_named_query_colour_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω c' U' z' base R)
    (hCover : ∀ a f, Jrw_chang_named_query_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω c U z a f → M.mem a A)
    (hquery : Jrw_chang_named_query_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω c U z a f) :
    Jrw_chang_named_query_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω c' U' z' a f := by
  have hfreal : M.mem f reals := by
    obtain_dep ⟨_, hf, _, _, _, _⟩ := hquery
    exact (hReals f).mpr hf
  have ha : M.mem a A := hCover a f hquery
  obtain_dep ⟨q, hq⟩ := (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).total a f
  have hqbase : M.mem q base := (hBase q).mpr ⟨a, ha, f, hfreal, hq⟩
  have hmem : M.mem q R := (hR q).mpr ⟨hqbase, a, f, hq, hquery⟩
  obtain_dep ⟨_hqbase', a', f', hcode', hquery'⟩ := (hR' q).mp hmem
  obtain ⟨rfl, rfl⟩ := (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))).injective hcode' hq
  exact hquery'

theoremₛ jrw_chang_named_queries_agree_of_same_colour_l
    {ω S C Q E A reals base levels sets enums colours R ν ξ c U z c' U' z' : M.Domain}
    (hReals : ∀ f, M.mem f reals ↔ Fn0_d ω ω f)
    (hBase : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) base A reals)
    (hLevels : Fn0_d S C levels) (hSets : Fn0_d S Q sets)
    (hEnums : Fn0_d S E enums)
    (hColourRead : ∀ ν R, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ν R colours ↔
      M.mem ν S ∧ Jrw_chang_named_query_colour_at_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω levels sets enums base ν R)
    (hνR : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ν R colours) (hξR : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ξ R colours)
    (hνc : Rd_entry_d ν c levels) (hνU : Rd_entry_d ν U sets)
    (hνz : Rd_entry_d ν z enums) (hξc : Rd_entry_d ξ c' levels)
    (hξU : Rd_entry_d ξ U' sets) (hξz : Rd_entry_d ξ z' enums)
    (hCover : ∀ a f, Jrw_chang_named_query_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω c U z a f → M.mem a A)
    (hCover' : ∀ a f, Jrw_chang_named_query_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω c' U' z' a f → M.mem a A) :
    Jrw_chang_named_queries_agree_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω c c' U U' z z' := by
  have hAtν := ((hColourRead ν R).mp hνR).2
  have hAtξ := ((hColourRead ξ R).mp hξR).2
  have hspecν := jrw_chang_named_colour_at_read_l V hLevels hSets hEnums hAtν hνc hνU hνz
  have hspecξ := jrw_chang_named_colour_at_read_l V hLevels hSets hEnums hAtξ hξc hξU hξz
  intro a f
  exact ⟨fun hquery => jrw_chang_named_query_colour_transfer_l V hReals hBase
      hspecν hspecξ hCover hquery,
    fun hquery => jrw_chang_named_query_colour_transfer_l V hReals hBase
      hspecξ hspecν hCover' hquery⟩

theoremₛ jrw_chang_named_query_colour_sat_transport_l
    {ω source X Src Ω τ S C Q E A reals base pool levels sets enums
      α two twoSet zero one : M.Domain}
    (hω : M.IsOmega ω) (hΩ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω) (ωΩ : M.mem ω Ω)
    (hS : Oc_stationary_d Ω S)
    (hα : M.IsCardinalOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) α base) (hατ : M.mem α τ)
    (hPool : M.IsPowerSetOf pool base)
    (hTwo : M.IsCardinalOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) two twoSet)
    (hTwoValues : ∀ value, M.mem value twoSet ↔ value = zero ∨ value = one)
    (hZeroOne : zero ≠ one)
    (smallPowers : ∀ γ, M.mem γ τ → ∃ δ, M.mem δ Ω ∧
      ∀ power, M.IsPowerSetOf power γ → M.IsCardinalOf (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) δ power)
    (hX : M.TransitiveSet X) (hm : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) source X Src)
    (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X Src) (hBaseX : M.mem base X)
    (hBase : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) base A reals)
    (hReals : ∀ f, M.mem f reals ↔ Fn0_d ω ω f)
    (hLevels : Fn0_d S C levels) (hSets : Fn0_d S Q sets)
    (hEnums : Fn0_d S E enums)
    (hEnumSpec : ∀ ν U z, M.mem ν S → Rd_entry_d ν U sets →
      Rd_entry_d ν z enums → Fn0_d ω U z)
    (hSyntax : Jrw_chang_named_query_colour_syntax_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X S levels sets enums base pool)
    (hCodeCover : ∀ ν c U z a f,
      Rd_entry_d ν c levels → Rd_entry_d ν U sets → Rd_entry_d ν z enums →
      Jrw_chang_named_query_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω c U z a f → M.mem a A) :
    ∃ S₄ R, Oc_stationary_d Ω S₄ ∧ M.MemberSubset S₄ S ∧ M.mem R pool ∧
      ∀ ν ξ, M.mem ν S₄ → M.mem ξ S₄ →
        ∀ c U z c' U' z',
          Rd_entry_d ν c levels → Rd_entry_d ν U sets → Rd_entry_d ν z enums →
          Rd_entry_d ξ c' levels → Rd_entry_d ξ U' sets → Rd_entry_d ξ z' enums →
          Fn0_d ω U z → Fn0_d ω U' z' →
          (∀ x, M.mem x U ↔ ∃ i, M.mem i ω ∧ Rd_entry_d i x z) →
          (∀ y, M.mem y U' ↔ ∃ i, M.mem i ω ∧ Rd_entry_d i y z') →
          (∀ i j, M.mem i ω → M.mem j ω →
            ((∃ x, Rd_entry_d i x z ∧ Rd_entry_d j x z) ↔
              (∃ y, Rd_entry_d i y z' ∧ Rd_entry_d j y z'))) →
          ∃ ψ, M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ψ U U' ∧
            (∀ a b, Rd_entry_d a b ψ ↔ M.mem a U ∧
              ∃ i, M.mem i ω ∧ Rd_entry_d i a z ∧ Rd_entry_d i b z') ∧
            ∀ p, Jrw_chang_sat_pair_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω c U p ↔
              Jrw_chang_sat_pair_image_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω c' U U' ψ p := by
  obtain_dep ⟨colours, colorCard, S₄, R, hColours, hColoursFn, hColourRead,
    hColorSmall, hColorCard, hColorPower, hS₄, hS₄S, hR, hConstant⟩ :=
    jrw_chang_named_query_stationary_colour_l V hω hΩ ωΩ hS hα hατ hPool hTwo
      hTwoValues hZeroOne smallPowers hX hm theory hBaseX hBase hLevels hSets hEnums
      hEnumSpec hSyntax
  refine ⟨S₄, R, hS₄, hS₄S, hR, ?_⟩
  intro ν ξ hνS₄ hξS₄ c U z c' U' z' hνc hνU hνz hξc hξU hξz hz hz'
    leftOnto rightOnto pattern
  have hquery := jrw_chang_named_queries_agree_of_same_colour_l V hReals hBase hLevels hSets
    hEnums hColourRead (hConstant ν hνS₄) (hConstant ξ hξS₄)
    hνc hνU hνz hξc hξU hξz
    (fun a f hq => hCodeCover ν c U z a f hνc hνU hνz hq)
    (fun a f hq => hCodeCover ξ c' U' z' a f hξc hξU hξz hq)
  exact jrw_chang_sat_pair_transport_l (ZFC.models_zf_l V) hω hz hz' leftOnto rightOnto pattern hquery

end ZFC

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
