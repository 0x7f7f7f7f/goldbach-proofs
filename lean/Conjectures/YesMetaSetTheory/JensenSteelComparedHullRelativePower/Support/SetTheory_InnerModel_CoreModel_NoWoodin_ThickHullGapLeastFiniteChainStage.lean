import Conjectures.YesMetaSetTheory.JensenSteelComparedHullRelativePower.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickHullGapArchiveHullInterpretation
import Conjectures.YesMetaSetTheory.JensenSteelComparedHullRelativePower.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickHullGapTermDefinability

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)

private theoremₛ js_gap_successor_unique_l (zf : M.Models ZF)
    {i j k : M.Domain} (hi : M.SuccessorOf i k) (hj : M.SuccessorOf j k) : i = j := by
  exact zf.1.eq_of_same_members i j (fun x => (hi x).trans (hj x).symm)

include V in
private theoremₛ js_gap_successor_mem_successor_l
    {i j k n : M.Domain}
    (hi : M.IsOrdinal i) (hk : M.IsOrdinal k)
    (hjk : M.mem j k) (hsucc : M.SuccessorOf i j)
    (hnk : M.SuccessorOf n k) : M.mem i n := by
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP (ZFC.models_zf_l V)) hi hk with hEq | hLess | hGreater
  · subst k
    exact (hnk i).mpr (Or.inr (fun _ => Iff.rfl))
  · exact (hnk i).mpr (Or.inl hLess)
  · rcases (hsucc k).mp hGreater with hkj | hkj
    · exact (KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l V)) k (hk.transitive j hjk k hkj)).elim
    · have eq := (ZFC.models_zf_l V).1.eq_of_same_members k j hkj
      exact (KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l V)) k (eq.symm ▸ hjk)).elim

include V in
private theoremₛ js_gap_natural_zero_or_successor_l
    {ω : M.Domain} (hω : M.IsOmega ω) :
    ∀ n, M.mem n ω → (∀ x, ¬ M.mem x n) ∨
      ∃ k, M.mem k ω ∧ M.SuccessorOf n k := by
  apply hω.induction (fun n => (∀ x, ¬ M.mem x n) ∨
    ∃ k, M.mem k ω ∧ M.SuccessorOf n k)
  · obtainₛ S, hs := ⟪n ∈ ω |
      (∀ x, x ∉ n) ∨ ∃ k, k ∈ ω ∧ Formula.satisfies_isSuccessor_iff(n, k)⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
    exact ⟨S, hs⟩
  · intro n hn
    exact Or.inl hn
  · intro n hn _ m nm
    exact Or.inr ⟨n, hn, nm⟩

include V in
private theoremₛ js_gap_chain_least_stage_l
    {ω gap G : M.Domain}
    (hω : M.IsOmega ω)
    (hgap : ∃ n B, M.mem n ω ∧ Rd_entry_d n B G ∧ M.mem gap B) :
    ∃ i B, M.mem i ω ∧ Rd_entry_d i B G ∧ M.mem gap B ∧
      ∀ j C, M.mem j i → Rd_entry_d j C G → ¬ M.mem gap C := by
  obtainₛ S, read := ⟪i ∈ ω | ∃ B, rd_entry0_sat_l(i, B, G) ∧ gap ∈ B⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  have inhabited : ∃ i, M.mem i S := by
    obtain_dep ⟨i, B, hi, row, hit⟩ := hgap
    exact ⟨i, (read i).mpr ⟨hi, B, row, hit⟩⟩
  obtain_dep ⟨i, hi, least⟩ := KP.mem_minimal_exists_d (ZF.modelsKP (ZFC.models_zf_l V)) inhabited
  obtain_dep ⟨hiω, B, hB, hit⟩ := (read i).mp hi
  exact ⟨i, B, hiω, hB, hit, fun j C hj row h =>
    least j ((read j).mpr ⟨(hω.isOrdinal (ZF.modelsKP (ZFC.models_zf_l V))).transitive i hiω j hj, C, row, h⟩) hj⟩

private theoremₛ js_gap_term_parameter_tail_l
    {ω A s n k zero e : M.Domain}
    (hω : M.IsOmega ω)
    (hnω : M.mem n ω) (hkω : M.mem k ω)
    (hnk : M.SuccessorOf n k)
    (hs : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) s n A)
    (hzeroEmpty : ∀ x, ¬ M.mem x zero)
    (hzeroN : M.mem zero n)
    (he : Rd_entry_d zero e s) :
    ∃ d, Fn0_d k A d ∧
      ∀ i x, Rd_entry_d i x s ↔
        (i = zero ∧ x = e) ∨
          ∃ j, M.SuccessorOf i j ∧ Rd_entry_d j x d := by
  classical
  have hkOrdinal : M.IsOrdinal k := hω.members_areOrdinals (ZF.modelsKP (ZFC.models_zf_l V)) k hkω
  have hfn : Fn0_d n A s := fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l V)) hs
  obtainₛ d, hdFn, hd :=
    ⟪j ∈ k ↦ x ∈ A |
      ∃ i, KP.succ0_sat_l(i, j) ∧ rd_entry0_sat_l(i, x, s)⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  case total =>
    intro j hj
    obtain_dep ⟨i, hsucc, hiω⟩ := hω.1.2 j ((hω.isOrdinal (ZF.modelsKP (ZFC.models_zf_l V))).transitive k hkω j hj)
    have hiN : M.mem i n := js_gap_successor_mem_successor_l V
      (hω.members_areOrdinals (ZF.modelsKP (ZFC.models_zf_l V)) i hiω) hkOrdinal hj hsucc hnk
    obtain ⟨x, hx, hrow⟩ := hs.2.2 i hiN
    exact ⟨x, i, hsucc, hrow⟩
  case unique =>
    intro j hj x y hx hy
    obtain_dep ⟨i, hi, hix⟩ := hx
    obtain_dep ⟨i', hi', hiy⟩ := hy
    have same : i = i' := js_gap_successor_unique_l (ZFC.models_zf_l V) hi hi'
    exact (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) hfn).1.2 i x y hix (same.symm ▸ hiy)
  case bound =>
    intro j x hj hrow
    obtain_dep ⟨i, _, hix⟩ := hrow
    exact hs.output_mem_of_pairMember hix
  refine ⟨d, fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l V)) hdFn, ?_⟩
  intro i x
  constructor
  · intro hix
    have hiN : M.mem i n := hs.input_mem_of_pairMember hix
    by_cases hiz : i = zero
    · subst i
      have hxe : x = e := (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) hfn).1.2 zero x e hix he
      exact Or.inl ⟨rfl, hxe⟩
    · have hiNonempty : ¬ ∀ y, ¬ M.mem y i := by
        intro hempty
        have hiZero : i = zero := V.1.eq_of_same_members i zero
          (fun y => ⟨fun hy => (hempty y hy).elim, fun hy => (hzeroEmpty y hy).elim⟩)
        exact hiz hiZero
      have hiω : M.mem i ω :=
        (hω.isOrdinal (ZF.modelsKP (ZFC.models_zf_l V))).transitive n hnω i hiN
      obtain ⟨j, hjω, hsucc⟩ :=
        (js_gap_natural_zero_or_successor_l V hω i hiω).resolve_left hiNonempty
      have hjK : M.mem j k := by
        rcases (hnk i).mp hiN with hik | hik
        · exact hkOrdinal.transitive i hik j hsucc.predecessor_mem
        · have eq := (ZFC.models_zf_l V).1.eq_of_same_members i k hik
          exact eq ▸ hsucc.predecessor_mem
      exact Or.inr ⟨j, hsucc, (hd j x).mpr ⟨hjK, i, hsucc, hix⟩⟩
  · rintro (⟨rfl, rfl⟩ | ⟨j, hsucc, hjd⟩)
    · exact he
    · obtain_dep ⟨i', hi', hix⟩ := ((hd j x).mp hjd).2
      have same : i' = i := js_gap_successor_unique_l (ZFC.models_zf_l V) hi' hsucc
      exact same ▸ hix

include V in
theoremₛ js_thick_gap_archive_row_least_finite_chain_stage_l
    {ω Ω δ τ universeSet allowed labels operation predefined gapBound
      seedFamily hullFamily gapFamily rowFamily graphFamily row stage index
      seedGraph hullGraph gapGraph : M.Domain}
    (hOmega : M.IsOmega ω)
    (hInterpreted : Js_thick_gap_archive_row_hull_interpreted_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ
      universeSet allowed labels operation predefined gapBound seedFamily hullFamily
      gapFamily rowFamily graphFamily row stage index seedGraph hullGraph gapGraph) :
    ∃ seed recordedHull gap chainSet entryGraph derivedHull,
      Js_thick_gap_archive_row_hull_interpretation_at_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ universeSet
        allowed labels operation predefined gapBound seedFamily hullFamily gapFamily
        rowFamily graphFamily row stage index seedGraph hullGraph gapGraph seed
        recordedHull gap chainSet entryGraph derivedHull ∧
      Js_thick_gap_archive_row_least_gap_d Ω predefined row stage index
        seedGraph hullGraph gapGraph ∧
      ((∃ zero A, M.mem zero ω ∧ (∀ x, ¬ M.mem x zero) ∧
          M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) zero A entryGraph ∧ A = seed ∧ M.mem gap seed) ∨
       ∃ i j A B n s t a,
         M.mem i ω ∧ M.mem j ω ∧ M.SuccessorOf i j ∧
         M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) j A entryGraph ∧ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) i B entryGraph ∧
         M.mem gap B ∧ ¬ M.mem gap A ∧
         Fc_step_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω labels operation A B ∧
         (∀ j' A', M.mem j' i → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) j' A' entryGraph →
           ¬ M.mem gap A') ∧
         M.mem n ω ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) s n A ∧
         M.mem t labels ∧ KPair_d M a t s ∧ Rd_entry_d a gap operation ∧
         ((∀ x, ¬ M.mem x n) ∨
          ∃ k e d, M.mem k ω ∧ M.SuccessorOf n k ∧ M.mem e A ∧
            Fn0_d k A d ∧ Js_gap_term_value_d V ω labels operation t e d gap)) := by
  classical
  obtain ⟨seed, recordedHull, gap, chainSet, entryGraph, derivedHull,
      hInterpretation, hLeast, _, i, A, hiω, hiA, hgapA⟩ :=
    js_thick_gap_archive_row_hull_interpreted_least_gap_l V hInterpreted
  have hchain : Fn0_d ω chainSet entryGraph :=
    fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l V)) hInterpretation.chainFunction
  obtain ⟨least, B, hleastω, hleastB, hleastGap, hmin⟩ :=
    js_gap_chain_least_stage_l V hOmega
      ⟨i, A, hiω, hiA, hgapA⟩
  refine ⟨seed, recordedHull, gap, chainSet, entryGraph, derivedHull,
    hInterpretation, hLeast, ?_⟩
  by_cases hempty : ∀ x, ¬ M.mem x least
  · left
    have hbase := hInterpretation.chainBase least hempty
    have eq : B = seed :=
      (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l V)) hchain).1.2 least B seed hleastB hbase
    exact ⟨least, B, hleastω, hempty, hleastB, eq, eq ▸ hleastGap⟩
  · right
    obtain ⟨j, hjω, hsucc⟩ :=
      (js_gap_natural_zero_or_successor_l V hOmega least hleastω).resolve_left hempty
    obtain ⟨A, _, hA⟩ := hInterpretation.chainFunction.2.2 j hjω
    have hstep := hInterpretation.chainSuccessor j least A B hsucc hA hleastB
    have hgapNotA : ¬ M.mem gap A := hmin j A hsucc.predecessor_mem hA
    have hvalue : Fc_value_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω labels operation A gap :=
      ((hstep gap).mp hleastGap).resolve_left hgapNotA
    obtain ⟨n, s, t, a, hn, hs, ht, hcode, hrow⟩ := hvalue
    refine ⟨least, j, A, B, n, s, t, a, hleastω, hjω, hsucc, hA, hleastB,
      hleastGap, hgapNotA, hstep, hmin, hn, hs, ht, hcode, hrow, ?_⟩
    by_cases hnempty : ∀ x, ¬ M.mem x n
    · exact Or.inl hnempty
    · right
      obtain ⟨k, hkω, hnk⟩ :=
        (js_gap_natural_zero_or_successor_l V hOmega n hn).resolve_left hnempty
      obtain ⟨zero, hzeroEmpty, _⟩ := hOmega.1.1
      have zeroOrdinal : M.IsOrdinal zero :=
        Structure.IsOrdinal.of_no_members hzeroEmpty
      have hkOrdinal : M.IsOrdinal k := hOmega.members_areOrdinals (ZF.modelsKP (ZFC.models_zf_l V)) k hkω
      have zeroK : zero = k ∨ M.mem zero k := by
        rcases KP.ordinal_trichotomy_l (ZF.modelsKP (ZFC.models_zf_l V)) zeroOrdinal hkOrdinal with hEq | hLess | hGreater
        · exact Or.inl hEq
        · exact Or.inr hLess
        · exact (hzeroEmpty k hGreater).elim
      have hzeroN : M.mem zero n := by
        rcases zeroK with hEq | hzK
        · subst zero
          exact hnk.predecessor_mem
        · exact (hnk zero).mpr (Or.inl hzK)
      obtain ⟨e, heA, hzeroRow⟩ := hs.2.2 zero hzeroN
      obtain ⟨d, hd, hread⟩ :=
        js_gap_term_parameter_tail_l V hOmega hn hkω hnk hs hzeroEmpty hzeroN hzeroRow
      have hrowTerm : Js_gap_term_row_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω labels operation t e d gap a :=
        ⟨n, A, s, zero, hn, hs, hzeroEmpty, hread, ht, hcode, hrow⟩
      exact ⟨k, e, d, hkω, hnk, heA, hd,
        (js_gap_term_value_iff_row_l V).mpr ⟨a, hrowTerm⟩⟩

include V in
theoremₛ js_thick_gap_archive_row_least_finite_chain_stage_skolem_l
    {ω Ω δ τ universeSet allowed labels operation predefined gapBound
      seedFamily hullFamily gapFamily rowFamily graphFamily row stage index
      seedGraph hullGraph gapGraph source u C S operationDomain : M.Domain}
    (hOmega : M.IsOmega ω)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source universeSet u C S labels operationDomain operation)
    (hInterpreted : Js_thick_gap_archive_row_hull_interpreted_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ
      universeSet allowed labels operation predefined gapBound seedFamily hullFamily
      gapFamily rowFamily graphFamily row stage index seedGraph hullGraph gapGraph) :
    ∃ seed recordedHull gap chainSet entryGraph derivedHull,
      Js_thick_gap_archive_row_hull_interpretation_at_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω Ω δ τ universeSet
        allowed labels operation predefined gapBound seedFamily hullFamily gapFamily
        rowFamily graphFamily row stage index seedGraph hullGraph gapGraph seed
        recordedHull gap chainSet entryGraph derivedHull ∧
      Js_thick_gap_archive_row_least_gap_d Ω predefined row stage index
        seedGraph hullGraph gapGraph ∧
      ((∃ zero A, M.mem zero ω ∧ (∀ x, ¬ M.mem x zero) ∧
          M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) zero A entryGraph ∧ A = seed ∧ M.mem gap seed) ∨
       ∃ i j A B n s t a,
         M.mem i ω ∧ M.mem j ω ∧ M.SuccessorOf i j ∧
         M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) j A entryGraph ∧ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) i B entryGraph ∧
         M.mem gap B ∧ ¬ M.mem gap A ∧
         Fc_step_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω labels operation A B ∧
         (∀ j' A', M.mem j' i → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) j' A' entryGraph →
           ¬ M.mem gap A') ∧
         M.mem n ω ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) s n A ∧
         M.mem t labels ∧ KPair_d M a t s ∧ Rd_entry_d a gap operation ∧
         Ssk_choice_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source universeSet u a gap ∧
         ((∀ x, ¬ M.mem x n) ∨
          ∃ k e d, M.mem k ω ∧ M.SuccessorOf n k ∧ M.mem e A ∧
            Fn0_d k A d ∧ Js_gap_term_value_d V ω labels operation t e d gap)) := by
  obtain ⟨seed, recordedHull, gap, chainSet, entryGraph, derivedHull,
      hInterpretation, hLeast, hsplit⟩ :=
    js_thick_gap_archive_row_least_finite_chain_stage_l V hOmega hInterpreted
  refine ⟨seed, recordedHull, gap, chainSet, entryGraph, derivedHull,
    hInterpretation, hLeast, ?_⟩
  rcases hsplit with hzero |
    ⟨i, j, A, B, n, s, t, a, hi, hj, hsucc, hA, hB, hgapB, hgapNotA,
      hstep, hmin, hn, hs, ht, hcode, hrow, hread⟩
  · exact Or.inl hzero
  · exact Or.inr ⟨i, j, A, B, n, s, t, a, hi, hj, hsucc, hA, hB, hgapB,
      hgapNotA, hstep, hmin, hn, hs, ht, hcode, hrow,
      skolem.select a gap hrow, hread⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
