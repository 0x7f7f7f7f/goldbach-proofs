import Conjectures.YesMetaSetTheory.JensenSteelTerminalSharedPairNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_StackCertifiedCandidateFamilyReflection
import YesMetaZFC.Model.SetTheory.Internal.UniformizationSource
import YesMetaZFC.Model.SetTheory.Source.Theory

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Stacking

universe u
variable {M : Structure.{u}}

set_predicate Js_certified_cofinal_admissible_d / js_certified_cofinal_admissible_m
    (D C B d r) in M :=
  ⟪d ∈ D ∧ r ∈ C ∧ ∃ X ∈ B, ∃ η ∈ B, ∃ P ∈ B, ∃ A ∈ B, ∃ q ∈ B,
      kpair0_sat_l(q, P, A) ∧ rd_triple0_sat_l(r, X, η, q) ∧
      ∀ x ∈ d, x ∈ η⟫

theoremₛ js_certified_cofinal_admissible_delta_l {n}
    (D C B d r : Term n) :
    (js_certified_cofinal_admissible_m D C B d r).IsDelta0 := by
  exact .conj (.mem ..) (.conj (.mem ..) (.existsMem _ (.existsMem _
    (.existsMem _ (.existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..)
      (.conj (rd_triple0_delta_l ..)
        (.forallMem _ (.mem ..))))))))))

noncomputable def js_certified_cofinal_admissible_schema : Delta0BinarySchema 3 where
  code := closedₛ js_certified_cofinal_admissible_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest
  delta0 := deltaₛ js_certified_cofinal_admissible_delta_l ..

theoremₛ js_certified_cofinal_admissible_denote_l
    (h : M.Models KP) (D C B d r : M.Domain) :
    js_certified_cofinal_admissible_schema.toBinarySchema.denote
      (⟨Fin.cases D (Fin.cases C (fun _ => B)), fun _ => D⟩ : Env M 3) d r ↔
      Js_certified_cofinal_admissible_d D C B d r := by
  unfold js_certified_cofinal_admissible_schema
  exact readₛ js_certified_cofinal_admissible_sat_l h.1 ..

set_predicate Js_certified_cofinal_least_d / js_certified_cofinal_least_m
    (D C B W d r) in M :=
  ⟪js_certified_cofinal_admissible_sat_l(D, C, B, d, r) ∧
    ∀ s ∈ C, js_certified_cofinal_admissible_sat_l(D, C, B, d, s) →
      s = r ∨ rd_entry0_sat_l(r, s, W)⟫

theoremₛ js_certified_cofinal_least_delta_l {n}
    (D C B W d r : Term n) :
    (js_certified_cofinal_least_m D C B W d r).IsDelta0 := by
  exact .conj (js_certified_cofinal_admissible_delta_l ..)
    (.forallMem _ (.imp (js_certified_cofinal_admissible_delta_l ..)
      (.disj (.atom _ _ _) (rd_entry0_delta_l ..))))

noncomputable def js_certified_cofinal_least_schema : Delta0BinarySchema 4 where
  code := closedₛ js_certified_cofinal_least_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 1) .newest
  delta0 := deltaₛ js_certified_cofinal_least_delta_l ..

theoremₛ js_certified_cofinal_least_denote_l
    (h : M.Models KP) (D C B W d r : M.Domain) :
    js_certified_cofinal_least_schema.toBinarySchema.denote
      (⟨Fin.cases D (Fin.cases C (Fin.cases B (fun _ => W))), fun _ => D⟩ : Env M 4) d r ↔
      Js_certified_cofinal_least_d D C B W d r := by
  unfold js_certified_cofinal_least_schema
  exact readₛ js_certified_cofinal_least_sat_l h.1 ..

private set_predicate Js_ground_preimage_d / js_ground_preimage_m
    (D ν ground d i) in M :=
  ⟪d ∈ D ∧ i ∈ ν ∧ rd_entry0_sat_l(i, d, ground)⟫

private theoremₛ js_ground_preimage_delta_l {n}
    (D ν ground d i : Term n) :
    (js_ground_preimage_m D ν ground d i).IsDelta0 := by
  exact .conj (.mem ..) (.conj (.mem ..) (rd_entry0_delta_l ..))

private noncomputable def js_ground_preimage_schema : Delta0BinarySchema 3 where
  code := closedₛ js_ground_preimage_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest
  delta0 := deltaₛ js_ground_preimage_delta_l ..

private theoremₛ js_ground_preimage_denote_l
    (h : M.Models KP) (D ν ground d i : M.Domain) :
    js_ground_preimage_schema.toBinarySchema.denote
      (⟨Fin.cases D (Fin.cases ν (fun _ => ground)), fun _ => D⟩ : Env M 3) d i ↔
      Js_ground_preimage_d D ν ground d i := by
  unfold js_ground_preimage_schema
  exact readₛ js_ground_preimage_sat_l h.1 ..

section SourceGroundRange

variable (Z : M.Models ZF)

theoremₛ js_stack_source_ground_cofinal_range_l
    {ω Psrc code relation ν Ω groundGraph stackHeight : M.Domain}
    (hω : M.IsOmega ω)
    (trPsrc : M.TransitiveSet Psrc)
    (smem : Smem_d (kp_pair_l (ZF.modelsKP Z)) code Psrc relation)
    (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP Z)) ω Psrc relation)
    (ground : Fn0_d ν stackHeight groundGraph)
    (hground : M.mem groundGraph Psrc) (hν : M.mem ν Psrc)
    (smallGround : ∃ μ, M.mem μ Ω ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) ν μ)
    (groundCofinal : ∀ γ, M.mem γ stackHeight →
      ∃ i d, M.mem i ν ∧ Rd_entry_d i d groundGraph ∧ M.mem γ d) :
    ∃ D, M.mem D Psrc ∧
      (∀ d, M.mem d D ↔ ∃ i, Rd_entry_d i d groundGraph) ∧
      (∀ γ, M.mem γ stackHeight → ∃ d, M.mem d D ∧ M.mem γ d) ∧
      (∃ μ, M.mem μ Ω ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) D μ) := by
  obtain_dep ⟨D, hD, hRange⟩ := sc_range_source_l Z hω trPsrc smem theory hground
  have rangeExact (d : M.Domain) : M.mem d D ↔ ∃ i, Rd_entry_d i d groundGraph := hRange d
  let preimageSchema := js_ground_preimage_schema
  let preimageEnv : Env M 3 :=
    ⟨Fin.cases D (Fin.cases ν (fun _ => groundGraph)), fun _ => D⟩
  have preimageTotal : ∀ d, M.mem d D →
      ∃ i, M.mem i ν ∧ preimageSchema.toBinarySchema.denote preimageEnv d i := by
    intro d hd
    obtain_dep ⟨i, hiEdge⟩ := (rangeExact d).mp hd
    have hiν : M.mem i ν := (ground.bound_l hiEdge).1
    exact ⟨i, hiν, (js_ground_preimage_denote_l (ZF.modelsKP Z) D ν groundGraph d i).mpr
      ⟨hd, hiν, hiEdge⟩⟩
  obtain_dep ⟨H, hH, hHfn, hHgraph⟩ :=
    sc_uniform_source_l Z hω trPsrc smem theory preimageSchema.toBinarySchema
      preimageSchema.delta0 preimageEnv
      (Fin.cases hD (Fin.cases hν (fun _ => hground))) hD hν preimageTotal
  have hHfun : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) H D ν := fn0_function_l (ZF.modelsKP Z) hHfn
  have hHinj : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) H D ν := by
    refine ⟨hHfun, ?_⟩
    intro d₁ d₂ i hd₁ hd₂
    have h₁ := (js_ground_preimage_denote_l (ZF.modelsKP Z) D ν groundGraph d₁ i).mp (hHgraph d₁ i hd₁)
    have h₂ := (js_ground_preimage_denote_l (ZF.modelsKP Z) D ν groundGraph d₂ i).mp (hHgraph d₂ i hd₂)
    exact (fn0_function_l (ZF.modelsKP Z) ground).1.2 i d₁ d₂ h₁.2.2 h₂.2.2
  have smallD : ∃ μ, M.mem μ Ω ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) D μ := by
    obtain_dep ⟨μ, hμΩ, _injν, injνSpec⟩ := smallGround
    exact ⟨μ, hμΩ, ZF.exists_compositionInjection Z (kp_pair_l (ZF.modelsKP Z)) hHinj injνSpec⟩
  have cofinalD : ∀ γ, M.mem γ stackHeight → ∃ d, M.mem d D ∧ M.mem γ d := by
    intro γ hγ
    obtain_dep ⟨i, d, _hi, hiEdge, hγd⟩ := groundCofinal γ hγ
    exact ⟨d, (rangeExact d).mpr ⟨i, hiEdge⟩, hγd⟩
  exact ⟨D, hD, rangeExact, cofinalD, smallD⟩

end SourceGroundRange

section CandidateAboveHeight

variable (Z : M.Models ZF)

theoremₛ js_stack_certified_candidate_above_height_l (Z : M.Models ZF)
    {Cfamily stackHeight heightCarrier : M.Domain}
    (seed : ∃ r X η P A, M.mem r Cfamily ∧ Rd_quad_d r X η P A)
    (ordinal : ∀ {r X η P A}, M.mem r Cfamily → Rd_quad_d r X η P A → M.IsOrdinal η)
    (layers : ∀ {r X η P A}, M.mem r Cfamily → Rd_quad_d r X η P A →
      Ra_level_d P X ∧ Ra_height_d η X)
    (higher : ∀ {r X η P A}, M.mem r Cfamily → Rd_quad_d r X η P A →
      ∃ s Y ζ Q B, M.mem s Cfamily ∧ Rd_quad_d s Y ζ Q B ∧ M.mem η ζ)
    (comparable : ∀ {r s X η P A Y ζ Q B}, M.mem r Cfamily → M.mem s Cfamily →
      Rd_quad_d r X η P A → Rd_quad_d s Y ζ Q B →
      Js_stack_sequence_comparison_d X η P A Y ζ Q B)
    (actualHeight : Ra_height_d stackHeight heightCarrier)
    (actualMembers : ∀ x, M.mem x heightCarrier ↔ ∃ r X η P A,
      M.mem r Cfamily ∧ Rd_quad_d r X η P A ∧ M.mem x X) :
    ∀ d, M.mem d stackHeight → ∃ r X η P A,
      M.mem r Cfamily ∧ Rd_quad_d r X η P A ∧ M.mem d η := by
  obtain_dep ⟨Seq, Carrier, b, δ, Cut, limb, limδ, stack, heightδ, trace,
    traceLevel, members, rows, rowBelow, noTriple, carrierData, localTrace⟩ :=
    js_stack_limit_carrier_l Z seed ordinal layers higher comparable
  have carrierSame : Carrier = heightCarrier :=
    Z.1.eq_of_same_members Carrier heightCarrier (fun x =>
      (members x).trans (actualMembers x).symm)
  have heightSame : δ = stackHeight :=
    Z.1.eq_of_same_members δ stackHeight (fun x => by
      rw [heightδ x, carrierSame, actualHeight x])
  intro d hd
  have hdδ : M.mem d δ := by rwa [heightSame]
  obtain_dep ⟨r, X, η, P, A, hr, row, hdη, _read⟩ := localTrace d hdδ
  exact ⟨r, X, η, P, A, hr, row, hdη⟩

end CandidateAboveHeight

section CandidateLeastGraph

variable (Z : M.Models ZF)

theoremₛ js_stack_certified_candidate_least_graph_l
    {ω Psrc code relation D Cfamily B W : M.Domain}
    (hω : M.IsOmega ω)
    (trPsrc : M.TransitiveSet Psrc)
    (smem : Smem_d (kp_pair_l (ZF.modelsKP Z)) code Psrc relation)
    (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP Z)) ω Psrc relation)
    (hD : M.mem D Psrc) (hCfamily : M.mem Cfamily Psrc)
    (hB : M.mem B Psrc) (trB : M.TransitiveSet B)
    (candidateBound : M.MemberSubset Cfamily B) (hW : M.mem W Psrc)
    (cover : ∀ d, M.mem d D → ∃ r X η P A,
      M.mem r Cfamily ∧ Rd_quad_d r X η P A ∧ ∀ x, M.mem x d → M.mem x η)
    (orderTrans : ∀ r s t, M.mem r Cfamily → M.mem s Cfamily → M.mem t Cfamily →
      Rd_entry_d r s W → Rd_entry_d s t W → Rd_entry_d r t W)
    (orderLinear : ∀ r s, M.mem r Cfamily → M.mem s Cfamily →
      Rd_entry_d r s W ∨ Rd_entry_d s r W)
    (orderWF : WellFounded (fun r s =>
      M.mem r Cfamily ∧ M.mem s Cfamily ∧ Rd_entry_d r s W ∧ r ≠ s)) :
    ∃ G, M.mem G Psrc ∧ Fn0_d D Cfamily G ∧
      ∀ d r, Rd_entry_d d r G → Js_certified_cofinal_least_d D Cfamily B W d r := by
  have admissibleCover : ∀ d, M.mem d D →
      ∃ r, M.mem r Cfamily ∧ Js_certified_cofinal_admissible_d D Cfamily B d r := by
    intro d hd
    obtain_dep ⟨r, X, η, P, A, hr, row, hsub⟩ := cover d hd
    have hrB : M.mem r B := candidateBound r hr
    obtain_dep ⟨hX, hη, hP, hA⟩ := Rd_quad_d.mem_l trB hrB row
    obtain_dep ⟨pairPA, hpairPA, tripleCode, htripleCode, hcode⟩ := row
    have h₀ := hcode.mem_l M trB hrB
    have h₁ := htripleCode.mem_l M trB h₀.2
    have hpairB : M.mem pairPA B := h₁.2
    exact ⟨r, hr, hd, hr, X, hX, η, hη, P, hP, A, hA, pairPA, hpairB,
      hpairPA, ⟨tripleCode, htripleCode, hcode⟩, hsub⟩
  have leastExists : ∀ d, M.mem d D →
      ∃ r, M.mem r Cfamily ∧ Js_certified_cofinal_admissible_d D Cfamily B d r ∧
        ∀ s, M.mem s Cfamily → Js_certified_cofinal_admissible_d D Cfamily B d s →
          s = r ∨ Rd_entry_d r s W := by
    intro d hd
    obtain_dep ⟨r₀, hr₀, hadm₀⟩ := admissibleCover d hd
    have search : ∀ r, M.mem r Cfamily →
        Js_certified_cofinal_admissible_d D Cfamily B d r →
        ∃ s, M.mem s Cfamily ∧ Js_certified_cofinal_admissible_d D Cfamily B d s ∧
          ∀ t, M.mem t Cfamily → Js_certified_cofinal_admissible_d D Cfamily B d t →
            t ≠ s → ¬ Rd_entry_d t s W := by
      intro r
      induction r using orderWF.induction with
      | h r ih =>
          intro hr hadm
          by_cases hmin : ∀ t, M.mem t Cfamily →
              Js_certified_cofinal_admissible_d D Cfamily B d t →
              t ≠ r → ¬ Rd_entry_d t r W
          · exact ⟨r, hr, hadm, hmin⟩
          · have smaller : ∃ t, M.mem t Cfamily ∧
                Js_certified_cofinal_admissible_d D Cfamily B d t ∧
                t ≠ r ∧ Rd_entry_d t r W := by
              apply Classical.byContradiction
              intro hNoSmaller
              exact hmin (fun t htC htAdm htNe htr =>
                hNoSmaller ⟨t, htC, htAdm, htNe, htr⟩)
            obtain_dep ⟨t, htC, htAdm, htNe, htr⟩ := smaller
            exact ih t ⟨htC, hr, htr, htNe⟩ htC htAdm
    obtain_dep ⟨r, hr, hadm, hmin⟩ := search r₀ hr₀ hadm₀
    refine ⟨r, hr, hadm, ?_⟩
    intro s hs hadms
    by_cases hsr : s = r
    · exact Or.inl hsr
    · right
      rcases orderLinear r s hr hs with hrs | hsrEdge
      · exact hrs
      · exact (hmin s hs hadms hsr hsrEdge).elim
  let leastSchema := js_certified_cofinal_least_schema
  let leastEnv : Env M 4 :=
    ⟨Fin.cases D (Fin.cases Cfamily (Fin.cases B (fun _ => W))), fun _ => D⟩
  have graphTotal : ∀ d, M.mem d D →
      ∃ r, M.mem r Cfamily ∧ leastSchema.toBinarySchema.denote leastEnv d r := by
    intro d hd
    obtain_dep ⟨r, hr, hadm, hleast⟩ := leastExists d hd
    exact ⟨r, hr, (js_certified_cofinal_least_denote_l (ZF.modelsKP Z) D Cfamily B W d r).mpr
      ⟨hadm, by
        intro s hs hadms
        rcases hleast s hs hadms with same | edge
        · subst s
          exact Or.inl (fun _ => Iff.rfl)
        · exact Or.inr edge⟩⟩
  obtain_dep ⟨G, hG, hGfn, hGleast⟩ :=
    sc_uniform_source_l Z hω trPsrc smem theory leastSchema.toBinarySchema
      leastSchema.delta0 leastEnv
      (Fin.cases hD (Fin.cases hCfamily (Fin.cases hB (fun _ => hW))))
      hD hCfamily graphTotal
  exact ⟨G, hG, hGfn, fun d r hdG =>
    (js_certified_cofinal_least_denote_l (ZF.modelsKP Z) D Cfamily B W d r).mp (hGleast d r hdG)⟩

end CandidateLeastGraph

section ForbiddenPreservation

variable (Z : M.Models ZF)

theoremₛ js_stack_certified_cofinal_range_forbidden_l
    {τ Cfamily R : M.Domain}
    (rangeSubset : M.MemberSubset R Cfamily)
    (forbidden : ∀ {r X η P A}, M.mem r Cfamily →
      Rd_quad_d r X η P A → ¬ M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ η) :
    ∀ {r X η P A}, M.mem r R → Rd_quad_d r X η P A →
      ¬ M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ η := by
  intro r X η P A hr row
  exact forbidden (rangeSubset r hr) row

end ForbiddenPreservation

section CertifiedCofinalIndex

variable (Z : M.Models ZF)

theoremₛ js_stack_certified_cofinal_index_choice_l
    {ω Psrc code relation Cfamily B Ω ν τ W groundGraph stackHeight heightCarrier : M.Domain}
    (hω : M.IsOmega ω)
    (trPsrc : M.TransitiveSet Psrc)
    (smem : Smem_d (kp_pair_l (ZF.modelsKP Z)) code Psrc relation)
    (theory : Sc_theory_d (kp_pair_l (ZF.modelsKP Z)) ω Psrc relation)
    (hCfamily : M.mem Cfamily Psrc) (hB : M.mem B Psrc)
    (trB : M.TransitiveSet B) (candidateBound : M.MemberSubset Cfamily B)
    (smallCfamily : ∃ ξ, M.mem ξ Ω ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) Cfamily ξ)
    (seed : ∃ r X η P A, M.mem r Cfamily ∧ Rd_quad_d r X η P A)
    (ordinal : ∀ {r X η P A}, M.mem r Cfamily → Rd_quad_d r X η P A → M.IsOrdinal η)
    (layers : ∀ {r X η P A}, M.mem r Cfamily → Rd_quad_d r X η P A →
      Ra_level_d P X ∧ Ra_height_d η X)
    (higher : ∀ {r X η P A}, M.mem r Cfamily → Rd_quad_d r X η P A →
      ∃ s Y ζ Q B, M.mem s Cfamily ∧ Rd_quad_d s Y ζ Q B ∧ M.mem η ζ)
    (comparable : ∀ {r s X η P A Y ζ Q B}, M.mem r Cfamily → M.mem s Cfamily →
      Rd_quad_d r X η P A → Rd_quad_d s Y ζ Q B →
      Js_stack_sequence_comparison_d X η P A Y ζ Q B)
    (actualHeight : Ra_height_d stackHeight heightCarrier)
    (actualMembers : ∀ x, M.mem x heightCarrier ↔ ∃ r X η P A,
      M.mem r Cfamily ∧ Rd_quad_d r X η P A ∧ M.mem x X)
    (ground : Fn0_d ν stackHeight groundGraph)
    (hground : M.mem groundGraph Psrc) (hν : M.mem ν Psrc)
    (groundCofinal : ∀ γ, M.mem γ stackHeight →
      ∃ i d, M.mem i ν ∧ Rd_entry_d i d groundGraph ∧ M.mem γ d)
    (smallGround : ∃ μ, M.mem μ Ω ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) ν μ)
    (hW : M.mem W Psrc)
    (orderTrans : ∀ r s t, M.mem r Cfamily → M.mem s Cfamily → M.mem t Cfamily →
      Rd_entry_d r s W → Rd_entry_d s t W → Rd_entry_d r t W)
    (orderLinear : ∀ r s, M.mem r Cfamily → M.mem s Cfamily →
      Rd_entry_d r s W ∨ Rd_entry_d s r W)
    (orderWF : WellFounded (fun r s =>
      M.mem r Cfamily ∧ M.mem s Cfamily ∧ Rd_entry_d r s W ∧ r ≠ s))
    (forbidden : ∀ {r X η P A}, M.mem r Cfamily →
      Rd_quad_d r X η P A → ¬ M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ η) :
    ∃ D G F R, M.mem D Psrc ∧ M.mem G Psrc ∧
      Fn0_d D Cfamily G ∧
      (∀ d r, Rd_entry_d d r G → Js_certified_cofinal_least_d D Cfamily B W d r) ∧
      M.mem F Psrc ∧ M.mem R Psrc ∧ Fn0_d D Cfamily F ∧
      (∀ r, M.mem r R ↔ ∃ d, M.mem d D ∧ Rd_entry_d d r F) ∧
      M.MemberSubset R Cfamily ∧
      (∃ μ, M.mem μ Ω ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) D μ) ∧
      (∃ ξ, M.mem ξ Ω ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) R ξ) ∧
      (∀ {r X η P A}, M.mem r R → Rd_quad_d r X η P A →
        ¬ M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ η) ∧
      ∀ γ, M.mem γ stackHeight → ∃ r X η P A,
        M.mem r R ∧ Rd_quad_d r X η P A ∧ M.mem γ η ∧
          ¬ M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ η := by
  obtain_dep ⟨D, hD, groundRangeExact, cofinalIntoHeight, smallD⟩ :=
    js_stack_source_ground_cofinal_range_l Z hω trPsrc smem theory ground hground hν
      smallGround groundCofinal
  have above :=
    js_stack_certified_candidate_above_height_l Z seed ordinal layers higher comparable
      actualHeight actualMembers
  have cover : ∀ d, M.mem d D → ∃ r X η P A,
      M.mem r Cfamily ∧ Rd_quad_d r X η P A ∧ ∀ x, M.mem x d → M.mem x η := by
    intro d hd
    obtain_dep ⟨i, hiEdge⟩ := (groundRangeExact d).mp hd
    have hdHeight : M.mem d stackHeight := (ground.bound_l hiEdge).2
    obtain_dep ⟨r, X, η, P, A, hr, row, hdη⟩ := above d hdHeight
    exact ⟨r, X, η, P, A, hr, row, (ordinal hr row).transitive d hdη⟩
  obtain_dep ⟨G, hG, hGfn, hGleast⟩ :=
    js_stack_certified_candidate_least_graph_l Z hω trPsrc smem theory hD hCfamily hB
      trB candidateBound hW cover orderTrans orderLinear orderWF
  have graphHeight : ∀ d r, Rd_entry_d d r G →
      ∃ X η P A, Rd_quad_d r X η P A ∧ ∀ x, M.mem x d → M.mem x η := by
    intro d r hdG
    have hleast := hGleast d r hdG
    obtain_dep ⟨_hd, _hr, X, _hX, η, _hη, P, _hP, A, _hA, pairPA, _hpairB,
      hpairPA, htripleCode, hsub⟩ := hleast.1
    exact ⟨X, η, P, A, ⟨pairPA, hpairPA, htripleCode⟩, hsub⟩
  obtain_dep ⟨μ, hμΩ, smallDμ⟩ := smallD
  obtain_dep ⟨F, R, hF, hR, hfn, rangeExact, rangeSubset, _hμΩ, _smallDμ,
    ξ, hξΩ, smallRange, cofinalRange⟩ :=
    js_stack_source_local_stack_height_selection_l Z hω trPsrc smem theory hD hCfamily
      hB trB candidateBound smallDμ hμΩ cofinalIntoHeight hGfn graphHeight smallCfamily
  have preserved : ∀ {r X η P A}, M.mem r R → Rd_quad_d r X η P A →
      ¬ M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) τ η :=
    js_stack_certified_cofinal_range_forbidden_l Z rangeSubset forbidden
  refine ⟨D, G, F, R, hD, hG, hGfn, hGleast, hF, hR, hfn, rangeExact, rangeSubset,
    ⟨μ, hμΩ, smallDμ⟩, ⟨ξ, hξΩ, smallRange⟩, preserved, ?_⟩
  intro γ hγ
  obtain_dep ⟨r, X, η, P, A, hr, row, hγη⟩ := cofinalRange γ hγ
  exact ⟨r, X, η, P, A, hr, row, hγη, preserved hr row⟩

end CertifiedCofinalIndex

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
