import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroSourceCountableCompleteness.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickHullGapArchiveNextSchema

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)
variable (hE : Extensional M)

set_predicate Js_thick_gap_archive_row_least_gap_d /
    js_thick_gap_archive_row_least_gap_m
    (Ω Q row stage index G H B) in M using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) :=
  ⟪Js_thick_gap_archive_row_code_d(row, stage, G, H, B) ∧
    ∃ A J c,
      rd_entry0_sat_l(index, A, G) ∧
      rd_entry0_sat_l(index, J, H) ∧
      rd_entry0_sat_l(index, c, B) ∧
      c ∈ Ω ∧ c ∈ J ∧ c ∉ Q ∧
      (∀ x, x ∈ Ω → x ∈ J → x ∉ Q →
        (Formula.satisfies_extensionalEq_iff_eq(x, c) ∨ c ∈ x))⟫

theoremₛ js_thick_gap_archive_row_least_gap_of_row_l
    {ω Ω δ τ X allowed T K Q g stage index seedFamily hullFamily gapFamily
      G H B row : M.Domain}
    (hRow : Js_thick_gap_archive_row_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g
      seedFamily hullFamily gapFamily row stage G H B)
    (hIndex : M.mem index stage) :
    Js_thick_gap_archive_row_least_gap_d Ω Q row stage index G H B := by
  obtain ⟨A, hA⟩ := hRow.archive.history.seeds.2.1 index hIndex
  obtain ⟨J, hJ⟩ := hRow.archive.history.hulls.2.1 index hIndex
  obtain ⟨c, hc⟩ := hRow.archive.history.gaps.2.1 index hIndex
  obtain ⟨cΩ, cJ, cOutside, cFirst⟩ :=
    hRow.archive.history.firstGaps index J c hJ.2 hc.2
  exact ⟨hRow.code, A, J, c, hA.2, hJ.2, hc.2, cΩ, cJ, cOutside, cFirst⟩

set_predicate Js_thick_gap_archive_next_least_d / js_thick_gap_archive_next_least_m
    (Ω Q initial nextRow) in M using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))), hE :=
  ⟪∀ length stage seeds hulls gaps,
      Formula.satisfies_isSequenceOfLength_iff(initial, length) →
      KP.succ0_sat_l(stage, length) →
      Js_thick_gap_archive_row_code_d(nextRow, stage, seeds, hulls, gaps) →
      Js_thick_gap_archive_row_least_gap_d(Ω, Q, nextRow, stage, length,
        seeds, hulls, gaps)⟫

def Js_thick_gap_archive_next_invariant_d
    (Ω Q δ zero baseRow initial nextRow : M.Domain) : Prop :=
  Js_thick_gap_archive_next_encoded_d V δ zero baseRow initial nextRow ∧
    Js_thick_gap_archive_next_least_d V Ω Q initial nextRow

noncomputable def js_thick_gap_archive_next_invariant_s : BinarySchema 5 := {
  code := closedₛ ((.conj
    (js_thick_gap_archive_next_encoded_m
      (.bound 4) (.bound 5) (.bound 6) (.bound 1) .newest)
    (js_thick_gap_archive_next_least_m
      (.bound 2) (.bound 3) (.bound 1) .newest)) : Formula 1 7) }

def js_thick_gap_archive_next_invariant_env
    (Ω Q δ zero baseRow : M.Domain) : Env M 5 :=
  ⟨Fin.cases Ω (Fin.cases Q (Fin.cases δ (Fin.cases zero (fun _ => baseRow)))),
    fun _ => baseRow⟩

theoremₛ js_thick_gap_archive_next_invariant_s_denote_l
    (ρ : Env M 5) (initial nextRow : M.Domain) :
    js_thick_gap_archive_next_invariant_s.denote ρ initial nextRow ↔
      Js_thick_gap_archive_next_invariant_d V (ρ.bound 0) (ρ.bound 1)
        (ρ.bound 2) (ρ.bound 3) (ρ.bound 4) initial nextRow := by
  simp only [js_thick_gap_archive_next_invariant_s, schema_read,
    Js_thick_gap_archive_next_invariant_d, Formula.satisfies_conj_iff,
    js_thick_gap_archive_next_encoded_sat_l V (ZFC.models_zf_l V).1,
    js_thick_gap_archive_next_least_sat_l V (ZFC.models_zf_l V).1,
    Definitional.Term.eval_newest]
  rfl

theoremₛ js_thick_gap_archive_next_invariant_encoded_l
    {Ω Q δ zero baseRow initial nextRow : M.Domain}
    (h : Js_thick_gap_archive_next_invariant_d V Ω Q δ zero baseRow initial nextRow) :
    Js_thick_gap_archive_next_encoded_d V δ zero baseRow initial nextRow :=
  h.1

theoremₛ js_thick_gap_archive_next_invariant_least_gap_l
    {Ω Q δ zero baseRow initial nextRow length stage seeds hulls gaps : M.Domain}
    (h : Js_thick_gap_archive_next_invariant_d V Ω Q δ zero baseRow initial nextRow)
    (hInitial : M.IsSequenceOfLength (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) initial length)
    (hStage : M.SuccessorOf stage length)
    (hCode : Js_thick_gap_archive_row_code_d nextRow stage seeds hulls gaps) :
    Js_thick_gap_archive_row_least_gap_d Ω Q nextRow stage length seeds hulls gaps :=
  h.2 length stage seeds hulls gaps hInitial hStage hCode

theoremₛ js_thick_gap_archive_successor_next_invariant_l
    {ω Ω δ κ τ X allowed T D K U Q g length successor previous
      seedFamily hullFamily gapFamily G H B base baseHull oldCode initial zero baseRow
      : M.Domain}
    (oldRow : Js_thick_gap_archive_row_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g
      seedFamily hullFamily gapFamily oldCode length G H B)
    (hω : M.IsOmega ω) (hcf : M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) κ δ) (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ)
    (ωΩ : M.mem ω Ω) (τΩ : M.mem τ Ω) (Ωκ : M.MemberSubset Ω κ)
    (δX : M.MemberSubset δ X) (top : Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X δ τ allowed X)
    (limit : M.IsLimitOrdinal Ω) (ΩX : M.MemberSubset Ω X)
    (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) K D X)
    (thickSpec : ∀ A, M.mem A U ↔ Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X δ τ allowed A)
    (defSpec : ∀ x, M.mem x Q ↔ Js_thick_def_member_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K U x)
    (hLengthSuccessor : M.SuccessorOf length previous)
    (hSuccessorOrdinal : M.IsOrdinal successor) (hSuccessor : M.SuccessorOf successor length)
    (baseRowEntry : Rd_entry_d previous base G)
    (baseHullRow : Rd_entry_d previous baseHull H)
    (seedRange : ∀ A, M.MemberSubset A δ → M.mem A seedFamily)
    (hullRange : ∀ J, M.MemberSubset J X → M.mem J hullFamily)
    (gapRange : M.MemberSubset Ω gapFamily)
    (gΩ : M.mem g Ω)
    (bounded : ∀ x, M.mem x Ω → M.mem x Q → M.mem x g)
    (cofinal : ∀ A J, Js_strong_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) δ τ allowed A → Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K A J →
      ∀ x, M.mem x Ω → ∃ y, (M.mem y Ω ∧ M.mem y J) ∧ M.mem x y)
    (hInitial : M.IsSequenceOfLength (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) initial length)
    (prefixExtends : ∀ α rowα, M.mem α length → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) α rowα initial →
      Js_thick_gap_archive_row_extends_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g
        seedFamily hullFamily gapFamily rowα oldCode) :
    ∃ newRow G' H' B' Γ J c,
      Js_thick_gap_archive_row_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g
        seedFamily hullFamily gapFamily newRow successor G' H' B' ∧
      Js_thick_gap_archive_row_extends_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ X allowed T K Q g
        seedFamily hullFamily gapFamily oldCode newRow ∧
      (∀ i x, Rd_entry_d i x G' ↔ Rd_entry_d i x G ∨ (i = length ∧ x = Γ)) ∧
      (∀ i x, Rd_entry_d i x H' ↔ Rd_entry_d i x H ∨ (i = length ∧ x = J)) ∧
      (∀ i x, Rd_entry_d i x B' ↔ Rd_entry_d i x B ∨ (i = length ∧ x = c)) ∧
      M.MemberSubset Γ base ∧ M.MemberSubset J baseHull ∧
      Js_thick_gap_archive_next_invariant_d V Ω Q δ zero baseRow initial newRow := by
  obtain ⟨newRow, G', H', B', Γ, J, c, hNew, hExtends, readG, readH, readB,
    Γbase, JbaseHull⟩ :=
    js_thick_gap_archive_successor_row_l V oldRow hω hcf regular ωΩ τΩ Ωκ δX top
      limit ΩX graph thickSpec defSpec hLengthSuccessor hSuccessorOrdinal hSuccessor
      baseRowEntry baseHullRow seedRange hullRange gapRange gΩ bounded cofinal
  have hEncoded : Js_thick_gap_archive_next_encoded_d V δ zero baseRow initial newRow := by
    apply js_thick_gap_archive_next_encoded_of_successor_l V
      (δ := δ) (zero := zero) (baseRow := baseRow) (previous := previous)
      hInitial hSuccessor hLengthSuccessor
      ((js_thick_gap_archive_row_code_iff_l).mpr hNew.code)
    intro α rowα hα hPair
    exact js_thick_gap_archive_row_extends_encoded_l V
      (js_thick_gap_archive_row_extends_trans_l
        (prefixExtends α rowα hα hPair) hExtends)
  have hLeast : Js_thick_gap_archive_row_least_gap_d Ω Q newRow successor length G' H' B' :=
    js_thick_gap_archive_row_least_gap_of_row_l V hNew hSuccessor.predecessor_mem
  refine ⟨newRow, G', H', B', Γ, J, c, hNew, hExtends,
    readG, readH, readB, Γbase, JbaseHull, hEncoded, ?_⟩
  intro len stage seeds hulls gaps hSequence hStage hCode
  obtain ⟨rfl, rfl, rfl, rfl⟩ := js_thick_gap_row_unique_l hCode hNew.code
  have hLengthEq : len = length := (ZFC.models_zf_l V).1.eq_of_same_members len length
    (fun x => (hSequence.2.2 x).trans (hInitial.2.2 x).symm)
  subst len
  exact hLeast

def Js_thick_gap_archive_prefix_invariant_d
    (I : kpair_convention_l.Interpretation M)
    (Ω Q length F : M.Domain) : Prop :=
  ∀ i row, M.PairMember I i row F →
    ∃ stage G H B A J c,
      Js_thick_gap_archive_row_code_d row stage G H B ∧
      M.SuccessorOf stage i ∧
      Rd_entry_d i A G ∧ Rd_entry_d i J H ∧ Rd_entry_d i c B ∧
      M.mem c Ω ∧ M.mem c J ∧ ¬ M.mem c Q ∧
      ∀ x, M.mem x Ω → M.mem x J → ¬ M.mem x Q →
        (x = c ∨ M.mem c x)

theoremₛ js_thick_gap_transfinite_choice_invariant_l
    (CM : M.Models ZFC) {ω Ω Q δ zero baseRow length : M.Domain}
    (hω : M.IsOmega ω) (hLength : M.IsOrdinal length)
    (step : ∀ i initial, M.mem i length →
      M.IsRecursiveSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (js_thick_gap_archive_next_invariant_s.denote
        (js_thick_gap_archive_next_invariant_env Ω Q δ zero baseRow)) initial i →
      ∃ nextRow, Js_thick_gap_archive_next_invariant_d V Ω Q δ zero baseRow initial nextRow) :
    ∃ F,
      M.IsRecursiveSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (js_thick_gap_archive_next_invariant_s.denote
        (js_thick_gap_archive_next_invariant_env Ω Q δ zero baseRow)) F length ∧
      Js_thick_gap_archive_prefix_invariant_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω Q length F ∧
      (∀ i j rowᵢ rowⱼ, M.mem i j → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) i rowᵢ F →
        M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) j rowⱼ F →
        Js_thick_gap_archive_row_encoded_extends_d rowᵢ rowⱼ) := by
  let ρ := js_thick_gap_archive_next_invariant_env Ω Q δ zero baseRow
  have read initial nextRow :
      js_thick_gap_archive_next_invariant_s.denote ρ initial nextRow ↔
        Js_thick_gap_archive_next_invariant_d V Ω Q δ zero baseRow initial nextRow :=
    js_thick_gap_archive_next_invariant_s_denote_l V ρ initial nextRow
  have stepφ : ∀ i initial, M.mem i length →
      M.IsRecursiveSequence (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (js_thick_gap_archive_next_invariant_s.denote ρ) initial i →
      ∃ nextRow, js_thick_gap_archive_next_invariant_s.denote ρ initial nextRow := by
    intro i initial hi hPrefix
    obtain ⟨nextRow, hNext⟩ := step i initial hi hPrefix
    exact ⟨nextRow, (read initial nextRow).mpr hNext⟩
  obtain ⟨F, hF⟩ := ZFC.transfinite_dependent_choice_l
    (I := (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))) CM hω hLength js_thick_gap_archive_next_invariant_s ρ stepφ
  refine ⟨F, hF, ?_, ?_⟩
  · intro i row hRow
    have hi : M.mem i length := (hF.1.2.2 i).mpr ⟨row, hRow⟩
    obtain ⟨initial, hRestriction, hNext⟩ := hF.2 i hi row hRow
    have hPrefix := hF.1.restriction hi hRestriction
    obtain ⟨hEncoded, hLeast⟩ := (read initial row).mp hNext
    obtain ⟨len, stage, G, H, B, hSequence, hSuccessor, hCode, _⟩ := hEncoded
    obtain ⟨_, A, J, c, hA, hJ, hc, cΩ, cJ, cOutside, cFirst⟩ :=
      hLeast len stage G H B hSequence hSuccessor hCode
    have hLengthEq : len = i := (ZFC.models_zf_l V).1.eq_of_same_members len i
      (fun x => (hSequence.2.2 x).trans (hPrefix.2.2 x).symm)
    subst len
    exact ⟨stage, G, H, B, A, J, c, hCode, hSuccessor,
      hA, hJ, hc, cΩ, cJ, cOutside, cFirst⟩
  · intro i j rowᵢ rowⱼ hij hRowᵢ hRowⱼ
    have hj : M.mem j length := (hF.1.2.2 j).mpr ⟨rowⱼ, hRowⱼ⟩
    obtain ⟨initial, hRestriction, hNext⟩ := hF.2 j hj rowⱼ hRowⱼ
    have hRowᵢPrefix : M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) i rowᵢ initial :=
      (hRestriction.2 i rowᵢ).mpr ⟨hij, hRowᵢ⟩
    obtain ⟨hEncoded, _⟩ := (read initial rowⱼ).mp hNext
    obtain ⟨len, _, _, _, _, hSequence, _, _, _, hExtends, _⟩ := hEncoded
    have hLengthEq : len = j := (ZFC.models_zf_l V).1.eq_of_same_members len j
      (fun x => (hSequence.2.2 x).trans ((hF.1.restriction hj hRestriction).2.2 x).symm)
    exact hExtends i rowᵢ (hLengthEq.symm ▸ hij) hRowᵢPrefix

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
