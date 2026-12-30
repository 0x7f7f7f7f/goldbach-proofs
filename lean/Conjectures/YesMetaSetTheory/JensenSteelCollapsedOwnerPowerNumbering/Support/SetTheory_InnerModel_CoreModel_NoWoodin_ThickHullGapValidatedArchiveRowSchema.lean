import Conjectures.YesMetaSetTheory.JensenSteelCollapsedOwnerPowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickHullGapRecursiveArchiveConstruction

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)
variable (hE : Extensional M)

set_predicate Js_thick_gap_archive_row_validated_d /
    js_thick_gap_archive_row_validated_m
    (Ω δ Q seedFamily hullFamily gapFamily rowFamily graphFamily
      row stage index G H B) in M using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))), hE :=
  ⟪Js_thick_gap_archive_bounded_row_code_d(row, stage, G, H, B, rowFamily, graphFamily) ∧
    KP.succ0_sat_l(stage, index) ∧
    ∃ A J c,
      rd_entry0_sat_l(index, A, G) ∧
      rd_entry0_sat_l(index, J, H) ∧
      rd_entry0_sat_l(index, c, B) ∧
      A ∈ seedFamily ∧ J ∈ hullFamily ∧ c ∈ gapFamily ∧
      (∀ x, x ∈ A → x ∈ δ) ∧
      c ∈ Ω ∧ c ∈ J ∧ c ∉ Q ∧
      (∀ x, x ∈ Ω → x ∈ J → x ∉ Q →
        (Formula.satisfies_extensionalEq_iff_eq(x, c) ∨ c ∈ x))⟫

include V in
theoremₛ js_thick_gap_archive_row_validated_of_full_l
    {ω Ω δ τ X allowed T K Q g seedFamily hullFamily gapFamily
      rowFamily graphFamily stage index G H B row : M.Domain}
    (hRow : Js_thick_gap_archive_row_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g
      seedFamily hullFamily gapFamily row stage G H B)
    (hSuccessor : M.SuccessorOf stage index)
    (hRowBound : M.mem row rowFamily)
    (hG : M.mem G graphFamily) (hH : M.mem H graphFamily) (hB : M.mem B graphFamily) :
    Js_thick_gap_archive_row_validated_d Ω δ Q seedFamily hullFamily gapFamily
      rowFamily graphFamily row stage index G H B := by
  have hIndex : M.mem index stage := hSuccessor.predecessor_mem
  obtain ⟨A, hA⟩ := hRow.archive.history.seeds.2.1 index hIndex
  obtain ⟨J, hJ⟩ := hRow.archive.history.hulls.2.1 index hIndex
  obtain ⟨c, hc⟩ := hRow.archive.history.gaps.2.1 index hIndex
  have hASeed : M.mem A seedFamily :=
    (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) hRow.archive.history.seeds).output_mem_of_pairMember hA.2
  have hJHull : M.mem J hullFamily :=
    (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) hRow.archive.history.hulls).output_mem_of_pairMember hJ.2
  have hcGap : M.mem c gapFamily :=
    (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) hRow.archive.history.gaps).output_mem_of_pairMember hc.2
  have hAδ : M.MemberSubset A δ :=
    fun x hx => (hRow.archive.history.strong index A hA.2).1.1 x hx
  obtain ⟨cΩ, cJ, cOutside, cFirst⟩ :=
    hRow.archive.history.firstGaps index J c hJ.2 hc.2
  refine ⟨?_, hSuccessor, A, J, c, hA.2, hJ.2, hc.2,
    hASeed, hJHull, hcGap, hAδ, cΩ, cJ, cOutside, cFirst⟩
  exact ⟨(js_thick_gap_archive_row_code_iff_l).mpr hRow.code,
    hRowBound, hG, hH, hB⟩

theoremₛ js_thick_gap_archive_row_least_gap_of_validated_l
    {Ω δ Q seedFamily hullFamily gapFamily rowFamily graphFamily
      row stage index G H B : M.Domain}
    (hValidated : Js_thick_gap_archive_row_validated_d Ω δ Q seedFamily hullFamily
      gapFamily rowFamily graphFamily row stage index G H B) :
    Js_thick_gap_archive_row_least_gap_d Ω Q row stage index G H B := by
  obtain ⟨hCode, _, A, J, c, hA, hJ, hc, _, _, _, _, cΩ, cJ, cOutside, cFirst⟩ :=
    hValidated
  exact ⟨hCode.1, A, J, c, hA, hJ, hc, cΩ, cJ, cOutside, cFirst⟩

include V in
theoremₛ js_thick_gap_archive_row_validated_reflect_at_l
    {ω Ω δ τ X allowed T K Q g seedFamily hullFamily gapFamily
      rowFamily graphFamily row stage index G H B : M.Domain}
    (hValidated : Js_thick_gap_archive_row_validated_d Ω δ Q seedFamily hullFamily
      gapFamily rowFamily graphFamily row stage index G H B)
    (seedInterpretation : ∀ A, M.mem A seedFamily → M.MemberSubset A δ →
      Js_strong_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) δ τ allowed A)
    (hullInterpretation : ∀ A J, M.mem A seedFamily → M.mem J hullFamily →
      Js_strong_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) δ τ allowed A →
      Rd_entry_d index A G → Rd_entry_d index J H →
      Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K A J) :
    ∃ A J c,
      Rd_entry_d index A G ∧ Rd_entry_d index J H ∧ Rd_entry_d index c B ∧
      M.mem A seedFamily ∧ M.mem J hullFamily ∧ M.mem c gapFamily ∧
      M.MemberSubset A δ ∧
      M.mem c Ω ∧ M.mem c J ∧ ¬ M.mem c Q ∧
      (∀ x, M.mem x Ω → M.mem x J → ¬ M.mem x Q → (x = c ∨ M.mem c x)) ∧
      Js_strong_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) δ τ allowed A ∧ Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K A J := by
  obtain ⟨_, _, A, J, c, hA, hJ, hc, hASeed, hJHull, hcGap, hAδ,
    cΩ, cJ, cOutside, cFirst⟩ := hValidated
  have hStrong : Js_strong_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) δ τ allowed A :=
    seedInterpretation A hASeed hAδ
  have hHull : Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K A J :=
    hullInterpretation A J hASeed hJHull hStrong hA hJ
  exact ⟨A, J, c, hA, hJ, hc, hASeed, hJHull, hcGap, hAδ,
    cΩ, cJ, cOutside, cFirst, hStrong, hHull⟩

set_predicate Js_thick_gap_archive_next_validation_clause_d /
    js_thick_gap_archive_next_validation_clause_m
    (Ω δ Q seedFamily hullFamily gapFamily rowFamily graphFamily initial nextRow) in M using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))), hE :=
  ⟪∀ length stage seeds hulls gaps,
      Formula.satisfies_isSequenceOfLength_iff(initial, length) →
      KP.succ0_sat_l(stage, length) →
      Js_thick_gap_archive_bounded_row_code_d(nextRow, stage, seeds, hulls, gaps,
        rowFamily, graphFamily) →
      Js_thick_gap_archive_row_validated_d(Ω, δ, Q, seedFamily, hullFamily,
        gapFamily, rowFamily, graphFamily, nextRow, stage, length, seeds, hulls, gaps)⟫

def Js_thick_gap_archive_next_validated_d
    (Ω δ Q seedFamily hullFamily gapFamily zero baseRow rowFamily graphFamily initial nextRow :
      M.Domain) : Prop :=
  Js_thick_gap_archive_next_bounded_encoded_d V δ zero baseRow rowFamily graphFamily
    initial nextRow ∧
  Js_thick_gap_archive_next_validation_clause_d V Ω δ Q seedFamily hullFamily gapFamily
    rowFamily graphFamily initial nextRow

noncomputable def js_thick_gap_archive_next_validated_s : BinarySchema 10 := {
  code := closedₛ (.conj
    (.conj (js_thick_gap_archive_next_encoded_m (.bound 3) (.bound 8) (.bound 9)
      (.bound 1) .newest)
      (js_thick_gap_archive_next_bounds_m (.bound 10) (.bound 11) (.bound 1) .newest))
    (js_thick_gap_archive_next_validation_clause_m
      (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7)
      (.bound 10) (.bound 11) (.bound 1) .newest)) }

def js_thick_gap_archive_next_validated_env
    (Ω δ Q seedFamily hullFamily gapFamily zero baseRow rowFamily graphFamily : M.Domain) :
    Env M 10 :=
  ⟨fun i => [Ω, δ, Q, seedFamily, hullFamily, gapFamily, zero, baseRow,
    rowFamily, graphFamily].get i, fun _ => graphFamily⟩

theoremₛ js_thick_gap_archive_next_validated_s_denote_l
    (ρ : Env M 10) (initial nextRow : M.Domain) :
    js_thick_gap_archive_next_validated_s.denote ρ initial nextRow ↔
      Js_thick_gap_archive_next_validated_d V (ρ.bound 0) (ρ.bound 1) (ρ.bound 2)
        (ρ.bound 3) (ρ.bound 4) (ρ.bound 5) (ρ.bound 6) (ρ.bound 7)
        (ρ.bound 8) (ρ.bound 9) initial nextRow := by
  simp only [js_thick_gap_archive_next_validated_s, schema_read,
    Js_thick_gap_archive_next_validated_d, Js_thick_gap_archive_next_bounded_encoded_d,
    Formula.satisfies_conj_iff,
    js_thick_gap_archive_next_encoded_sat_l V (ZFC.models_zf_l V).1,
    js_thick_gap_archive_next_bounds_sat_l V (ZFC.models_zf_l V).1,
    js_thick_gap_archive_next_validation_clause_sat_l V (ZFC.models_zf_l V).1,
    Definitional.Term.eval_newest]
  rfl

theoremₛ js_thick_gap_archive_next_validated_env_read_l
    (Ω δ Q seedFamily hullFamily gapFamily zero baseRow rowFamily graphFamily
      initial nextRow : M.Domain) :
    js_thick_gap_archive_next_validated_s.denote
      (js_thick_gap_archive_next_validated_env Ω δ Q seedFamily hullFamily gapFamily
        zero baseRow rowFamily graphFamily) initial nextRow ↔
      Js_thick_gap_archive_next_validated_d V Ω δ Q seedFamily hullFamily gapFamily
        zero baseRow rowFamily graphFamily initial nextRow := by
  let ρ := js_thick_gap_archive_next_validated_env Ω δ Q seedFamily hullFamily gapFamily
    zero baseRow rowFamily graphFamily
  have read := js_thick_gap_archive_next_validated_s_denote_l V ρ initial nextRow
  have h0 : ρ.bound 0 = Ω := by rfl
  have h1 : ρ.bound 1 = δ := by rfl
  have h2 : ρ.bound 2 = Q := by rfl
  have h3 : ρ.bound 3 = seedFamily := by rfl
  have h4 : ρ.bound 4 = hullFamily := by rfl
  have h5 : ρ.bound 5 = gapFamily := by rfl
  have h6 : ρ.bound 6 = zero := by rfl
  have h7 : ρ.bound 7 = baseRow := by rfl
  have h8 : ρ.bound 8 = rowFamily := by rfl
  have h9 : ρ.bound 9 = graphFamily := by rfl
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9] at read
  exact read

include V in
theoremₛ js_thick_gap_archive_next_validated_of_recursive_next_l
    {ω Ω δ τ X allowed T K Q g seedFamily hullFamily gapFamily
      rowFamily graphFamily zero baseRow initial nextRow : M.Domain}
    (hNext : Js_thick_gap_archive_recursive_next_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g
      seedFamily hullFamily gapFamily rowFamily graphFamily zero baseRow initial nextRow) :
    Js_thick_gap_archive_next_validated_d V Ω δ Q seedFamily hullFamily gapFamily
      zero baseRow rowFamily graphFamily initial nextRow := by
  obtain ⟨length, stage, G, H, B, hNext⟩ := hNext
  refine ⟨?_, ?_⟩
  · change Js_thick_gap_archive_next_bounded_encoded_d V δ zero baseRow
      rowFamily graphFamily initial nextRow
    exact js_thick_gap_archive_recursive_next_bounded_encoded_l V
      ⟨length, stage, G, H, B, hNext⟩
  · intro len stage' seeds hulls gaps hSequence hSuccessor hCode
    have hLen : len = length := (ZFC.models_zf_l V).1.eq_of_same_members _ _
      (fun x => (hSequence.2.2 x).trans (hNext.sequence.2.2 x).symm)
    subst len
    obtain ⟨rfl, rfl, rfl, rfl⟩ := js_thick_gap_row_unique_l hCode.1 hNext.row.code
    exact js_thick_gap_archive_row_validated_of_full_l V hNext.row hSuccessor
      hCode.2.1 hCode.2.2.1 hCode.2.2.2.1 hCode.2.2.2.2

include V in
theoremₛ js_thick_gap_archive_recursive_validated_of_semantic_l
    {ω Ω δ τ X allowed T K Q g length seedFamily hullFamily gapFamily
      rowFamily graphFamily zero baseRow F : M.Domain}
    (hF : M.IsRecursiveSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
      (fun initial nextRow => Js_thick_gap_archive_recursive_next_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X
        allowed T K Q g seedFamily hullFamily gapFamily rowFamily graphFamily
        zero baseRow initial nextRow) F length) :
    M.IsRecursiveSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
      (js_thick_gap_archive_next_validated_s.denote
        (js_thick_gap_archive_next_validated_env Ω δ Q seedFamily hullFamily gapFamily
          zero baseRow rowFamily graphFamily)) F length := by
  refine ⟨hF.1, ?_⟩
  intro i hi row hrow
  obtain ⟨initial, hRestriction, hNext⟩ := hF.2 i hi row hrow
  refine ⟨initial, hRestriction, ?_⟩
  exact (js_thick_gap_archive_next_validated_env_read_l V Ω δ Q seedFamily hullFamily
    gapFamily zero baseRow rowFamily graphFamily initial row).mpr
      (js_thick_gap_archive_next_validated_of_recursive_next_l V hNext)

def Js_thick_gap_archive_validated_prefix_d
    (I : kpair_convention_l.Interpretation M)
    (Ω δ Q seedFamily hullFamily gapFamily length F : M.Domain) : Prop :=
  Js_thick_gap_archive_prefix_invariant_d I Ω Q length F ∧
    ∀ i row, M.PairMember I i row F →
      ∃ stage G H B A J c,
        Js_thick_gap_archive_row_code_d row stage G H B ∧
        M.SuccessorOf stage i ∧
        Rd_entry_d i A G ∧ Rd_entry_d i J H ∧ Rd_entry_d i c B ∧
        M.mem A seedFamily ∧ M.mem J hullFamily ∧ M.mem c gapFamily ∧
        M.MemberSubset A δ ∧
        M.mem c Ω ∧ M.mem c J ∧ ¬ M.mem c Q ∧
        ∀ x, M.mem x Ω → M.mem x J → ¬ M.mem x Q → (x = c ∨ M.mem c x)

include V in
theoremₛ js_thick_gap_archive_validated_prefix_l
    {Ω δ Q seedFamily hullFamily gapFamily zero baseRow rowFamily graphFamily
      length F : M.Domain}
    (hF : M.IsRecursiveSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
      (js_thick_gap_archive_next_validated_s.denote
        (js_thick_gap_archive_next_validated_env Ω δ Q seedFamily hullFamily gapFamily
          zero baseRow rowFamily graphFamily)) F length) :
    Js_thick_gap_archive_validated_prefix_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω δ Q seedFamily hullFamily gapFamily
      length F := by
  have read initial nextRow :
      js_thick_gap_archive_next_validated_s.denote
        (js_thick_gap_archive_next_validated_env Ω δ Q seedFamily hullFamily gapFamily
          zero baseRow rowFamily graphFamily) initial nextRow ↔
      Js_thick_gap_archive_next_validated_d V Ω δ Q seedFamily hullFamily gapFamily
        zero baseRow rowFamily graphFamily initial nextRow :=
    js_thick_gap_archive_next_validated_env_read_l V Ω δ Q seedFamily hullFamily
      gapFamily zero baseRow rowFamily graphFamily initial nextRow
  have legal : ∀ i row, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) i row F →
      ∃ stage G H B A J c,
        Js_thick_gap_archive_row_code_d row stage G H B ∧
        M.SuccessorOf stage i ∧
        Rd_entry_d i A G ∧ Rd_entry_d i J H ∧ Rd_entry_d i c B ∧
        M.mem A seedFamily ∧ M.mem J hullFamily ∧ M.mem c gapFamily ∧
        M.MemberSubset A δ ∧
        M.mem c Ω ∧ M.mem c J ∧ ¬ M.mem c Q ∧
        ∀ x, M.mem x Ω → M.mem x J → ¬ M.mem x Q → (x = c ∨ M.mem c x) := by
    intro i row hrow
    have hi : M.mem i length := (hF.1.2.2 i).mpr ⟨row, hrow⟩
    obtain ⟨initial, hRestriction, hNext⟩ := hF.2 i hi row hrow
    obtain ⟨⟨_hEncoded, hBounds⟩, hValidated⟩ := (read initial row).mp hNext
    obtain ⟨len, stage, G, H, B, hSequence, hSuccessor, hCode, hRowBound, hGBound, hHBound, hBBound⟩ := hBounds
    have hPrefix := hF.1.restriction hi hRestriction
    have hLen : len = i := (ZFC.models_zf_l V).1.eq_of_same_members _ _
      (fun x => (hSequence.2.2 x).trans (hPrefix.2.2 x).symm)
    subst len
    obtain ⟨hBounded, _, A, J, c, hA, hJ, hc, hASeed, hJHull, hcGap, hAδ,
      cΩ, cJ, cOutside, cFirst⟩ :=
      hValidated i stage G H B hSequence hSuccessor
        ⟨hCode, hRowBound, hGBound, hHBound, hBBound⟩
    exact ⟨stage, G, H, B, A, J, c, hBounded.1, hSuccessor, hA, hJ, hc,
      hASeed, hJHull, hcGap, hAδ, cΩ, cJ, cOutside, cFirst⟩
  refine ⟨?_, legal⟩
  intro i row hrow
  obtain ⟨stage, G, H, B, A, J, c, hCode, hSuccessor, hA, hJ, hc,
    _, _, _, _, cΩ, cJ, cOutside, cFirst⟩ := legal i row hrow
  exact ⟨stage, G, H, B, A, J, c, hCode, hSuccessor, hA, hJ, hc,
    cΩ, cJ, cOutside, cFirst⟩

include V in
theoremₛ js_thick_gap_archive_recursive_construction_validated_l
    {ω Ω δ τ X allowed T K Q g length seedFamily hullFamily gapFamily
      rowFamily graphFamily zero baseRow F : M.Domain}
    (hF : M.IsRecursiveSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
      (fun initial nextRow => Js_thick_gap_archive_recursive_next_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X
        allowed T K Q g seedFamily hullFamily gapFamily rowFamily graphFamily
        zero baseRow initial nextRow) F length) :
    M.IsRecursiveSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
      (js_thick_gap_archive_next_validated_s.denote
        (js_thick_gap_archive_next_validated_env Ω δ Q seedFamily hullFamily gapFamily
          zero baseRow rowFamily graphFamily)) F length ∧
    Js_thick_gap_archive_validated_prefix_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω δ Q seedFamily hullFamily gapFamily
      length F := by
  have hValidatedF := js_thick_gap_archive_recursive_validated_of_semantic_l V hF
  exact ⟨hValidatedF, js_thick_gap_archive_validated_prefix_l V hValidatedF⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
