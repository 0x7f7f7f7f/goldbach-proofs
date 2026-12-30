import Conjectures.YesMetaSetTheory.JensenSteelTerminalSharedPairNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_StackSourceRecordOrderType

/-! # 可容许源内记录点初段的规范秩

先分离任意序数初段，再证明空段基例以及两种后继步。新增最大点的后继步
实际把旧秩图和新点的配对插入原源；极限步仍需要源内的超限归纳或相干并。
最后加强现有记录点消费者的结论：源内秩图给出源内严格递增共尾序列。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal

universe u
variable {M : Structure.{u}}

private set_predicate Js_segment_d / js_segment_m (D β i) in M :=
  ⟪i ∈ D ∧ i ∈ β⟫

private theoremₛ js_segment_delta_l {d} (D β i : Term d) :
    (js_segment_m D β i).IsDelta0 := by
  exact .conj (.mem ..) (.mem ..)

/-- 任意源内序数初段都可在同一源中分离。 -/
theoremₛ js_source_segment_l
    (Z : M.Models ZF) {A α Y D β : M.Domain}
    (oa : M.IsOrdinal α) (hY : Ja_value_d A α Y)
    (hD : M.mem D Y) (hβ : M.mem β Y) :
    ∃ E, M.mem E Y ∧ M.MemberSubset E β ∧
      ∀ i, M.mem i E ↔ M.mem i D ∧ M.mem i β := by
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ js_segment_m (.bound 1) (.bound 2) .newest
    delta0 := by
      rw [Definitional.ClosedFormula.erase_of_open]
      exact js_segment_delta_l .. }
  let ρ : Env M 2 := ⟨Fin.cases D (fun _ => β), fun _ => D⟩
  have read i : φ.toUnarySchema.denote ρ i ↔ M.mem i D ∧ M.mem i β := by
    simp only [φ, schema_read, js_segment_m,
      Formula.satisfies_conj_iff, Formula.satisfies_mem_iff]
    rfl
  obtain_dep ⟨E, hEY, hE⟩ :=
    ja_separation_l Z oa hY hD φ ρ (Fin.cases hD (fun _ => hβ))
  refine ⟨E, hEY, fun i hi => ((read i).mp ((hE i).mp hi).2).2, ?_⟩
  intro i
  exact ⟨fun hi => (read i).mp ((hE i).mp hi).2,
    fun hi => (hE i).mpr ⟨hi.1, (read i).mpr hi⟩⟩

/-- 空初段的空图就是零高度的规范秩图，且零和空图都在源中。 -/
theoremₛ js_source_empty_segment_rank_l
    (Z : M.Models ZF) {ω A α Y E : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hY : Ja_value_d A α Y)
    (hEY : M.mem E Y) (hωY : M.mem ω Y)
    (hempty : ∀ i, ¬ M.mem i E) :
    ∃ τ r, M.mem τ Y ∧ M.mem r Y ∧ M.IsOrdinal τ ∧
      Or_subset_rank_d (kp_pair_l (ZF.modelsKP Z)) E τ r := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  obtain_dep ⟨z, zero, hzω⟩ := hw.1.1
  have oz : M.IsOrdinal z := (hw.isOrdinal k).mem hzω
  have hzY : M.mem z Y :=
    ja_value_trans_l (ZF.models_kpi_l Z) hY ω hωY z hzω
  have hEz : E = z := Z.1.eq_of_same_members E z (fun i =>
    ⟨fun hi => (hempty i hi).elim, fun hi => (zero i hi).elim⟩)
  subst E
  have rel : M.IsSetRelation I z := fun q hq => (zero q hq).elim
  have func : ∀ a b c, Rd_entry_d a b z → Rd_entry_d a c z → b = c := by
    intro a b c hab hac
    obtain ⟨p, _, hp⟩ := hab
    exact (zero p hp).elim
  have domain : M.IsDomainOf I z z := fun a =>
    ⟨fun ha => (zero a ha).elim, fun ⟨b, hb⟩ => by
      obtain ⟨p, _, hp⟩ := hb
      exact (zero p hp).elim⟩
  have total : ∀ a, M.mem a z → ∃ b, M.mem b z ∧ Rd_entry_d a b z :=
    fun a ha => (zero a ha).elim
  have inj : ∀ a b c, Rd_entry_d a c z → Rd_entry_d b c z → a = b := by
    intro a b c hac hbc
    obtain ⟨p, _, hp⟩ := hac
    exact (zero p hp).elim
  have surj : ∀ b, M.mem b z → ∃ a, M.mem a z ∧ Rd_entry_d a b z :=
    fun b hb => (zero b hb).elim
  have bij : M.IsSetBijectionFromTo I z z z :=
    ⟨⟨⟨⟨rel, func⟩, domain, total⟩, inj⟩, surj⟩
  have rankprop : ∀ a i, M.PairMember I a i z →
      ∀ j, M.mem j i ↔ ∃ v, M.mem v z ∧ M.mem v a ∧ M.PairMember I v j z := by
    intro a i ai j
    obtain ⟨p, _, hp⟩ := ai
    exact (zero p hp).elim
  exact ⟨z, z, hzY, hzY, oz, oz, bij, rankprop⟩

/-- 初段末尾出现新最大点时，规范秩图增加一项且高度增加一。 -/
theoremₛ js_source_segment_rank_succ_l
    (Z : M.Models ZF) {A α Y D β E τ r : M.Domain}
    (oa : M.IsOrdinal α) (hY : Ja_value_d A α Y)
    (hDY : M.mem D Y) (hβY : M.mem β Y) (hEY : M.mem E Y)
    (hτY : M.mem τ Y) (hrY : M.mem r Y) (oβ : M.IsOrdinal β)
    (cut : ∀ i, M.mem i E ↔ M.mem i D ∧ M.mem i β)
    (hβD : M.mem β D)
    (rank : Or_subset_rank_d (kp_pair_l (ZF.modelsKP Z)) E τ r) :
    ∃ δ σ ρ C, M.mem δ Y ∧ M.mem σ Y ∧ M.mem ρ Y ∧ M.mem C Y ∧
      M.SuccessorOf δ β ∧ M.SuccessorOf σ τ ∧ M.IsOrdinal σ ∧
      (∀ i, M.mem i C ↔ M.mem i D ∧ M.mem i δ) ∧
      Or_subset_rank_d (kp_pair_l (ZF.modelsKP Z)) C σ ρ := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let K := ZF.models_kpi_l Z
  have cl := (ja_value_closed_l K oa hY).1
  obtain_dep ⟨δ, _, hδβ⟩ := KP.ordinal_successor_l k oβ
  have hδY : M.mem δ Y := rd_succ_closed_l k cl hβY hδβ
  obtain_dep ⟨C, hCY, _, hC⟩ := js_source_segment_l Z oa hY hDY hδY
  obtain_dep ⟨σ, oσ, hστ⟩ := KP.ordinal_successor_l k rank.1
  have hσY : M.mem σ Y := rd_succ_closed_l k cl hτY hστ
  obtain_dep ⟨w, hw⟩ := I.total β τ
  have hwY : M.mem w Y :=
    cl .opair β τ β hβY hτY hβY w (rd_opair_value_l Z.1 hw)
  obtain_dep ⟨ρ, hρY, hρ⟩ := rd_insert_closed_l k cl hrY hwY
  have entry a i : Rd_entry_d a i ρ ↔
      Rd_entry_d a i r ∨ (a = β ∧ i = τ) := by
    constructor
    · rintro ⟨p, tag, hp⟩
      rcases (hρ p).mp hp with hp | rfl
      · exact Or.inl ⟨p, tag, hp⟩
      · obtain ⟨rfl, rfl⟩ := kpair_injective_l M tag hw
        exact Or.inr ⟨rfl, rfl⟩
    · rintro (hr | ⟨rfl, rfl⟩)
      · obtain ⟨p, tag, hp⟩ := hr
        exact ⟨p, tag, (hρ p).mpr (Or.inl hp)⟩
      · exact ⟨w, hw, (hρ w).mpr (Or.inr rfl)⟩
  have old_inC {a : M.Domain} (ha : M.mem a E) : M.mem a C := by
    have ha' := (cut a).mp ha
    exact (hC a).mpr ⟨ha'.1, (hδβ a).mpr (Or.inl ha'.2)⟩
  have beta_inC : M.mem β C := (hC β).mpr ⟨hβD, hδβ.predecessor_mem⟩
  have old_output {a i : M.Domain} (ai : M.PairMember I a i r) : M.mem i τ :=
    rank.2.1.1.1.output_mem_of_pairMember ai
  have old_total {a : M.Domain} (ha : M.mem a E) :
      ∃ i, M.mem i τ ∧ Rd_entry_d a i ρ := by
    obtain ⟨i, hi, hai⟩ := rank.2.1.1.1.2.2 a ha
    exact ⟨i, hi, (entry a i).mpr (Or.inl hai)⟩
  have rel : M.IsSetRelation I ρ := fun p hp => by
    rcases (hρ p).mp hp with hp | rfl
    · exact rank.2.1.1.1.1.1 p hp
    · exact ⟨β, τ, hw⟩
  have func : ∀ a i j, Rd_entry_d a i ρ → Rd_entry_d a j ρ → i = j := by
    intro a i j hai haj
    rcases (entry a i).mp hai with hai | ⟨ha, hi⟩
    · rcases (entry a j).mp haj with haj | ⟨ha, _⟩
      · exact rank.2.1.1.1.1.2 a i j hai haj
      · subst a
        exact (KP.mem_irrefl_d k β
          ((cut β).mp (rank.2.1.1.1.input_mem_of_pairMember hai)).2).elim
    · subst a
      subst i
      rcases (entry β j).mp haj with haj | ⟨ha, hj⟩
      · exact (KP.mem_irrefl_d k β
          ((cut β).mp (rank.2.1.1.1.input_mem_of_pairMember haj)).2).elim
      · exact hj.symm
  have total : ∀ a, M.mem a C → ∃ i, M.mem i σ ∧ Rd_entry_d a i ρ := by
    intro a ha
    rcases (hC a).mp ha with ⟨haD, haδ⟩
    rcases (hδβ a).mp haδ with haβ | eq
    
    · obtain ⟨i, hi, hai⟩ := old_total ((cut a).mpr ⟨haD, haβ⟩)
      exact ⟨i, (hστ i).mpr (Or.inl hi), hai⟩
    · have ab := Z.1.eq_of_same_members a β eq
      exact ⟨τ, hστ.predecessor_mem, (entry a τ).mpr (Or.inr ⟨ab, rfl⟩)⟩
  have domain : M.IsDomainOf I C ρ := fun a =>
    ⟨fun ha => by
      obtain ⟨i, _, hai⟩ := total a ha
      exact ⟨i, hai⟩,
    fun ⟨i, hai⟩ => by
      rcases (entry a i).mp hai with hai | ⟨rfl, rfl⟩
      · exact old_inC (rank.2.1.1.1.input_mem_of_pairMember hai)
      · exact beta_inC⟩
  have inj : ∀ a b i, Rd_entry_d a i ρ → Rd_entry_d b i ρ → a = b := by
    intro a b i hai hbi
    rcases (entry a i).mp hai with hai | ⟨ha, it⟩
    · rcases (entry b i).mp hbi with hbi | ⟨hb, it⟩
      · exact rank.2.1.1.2 a b i hai hbi
      · exact (KP.mem_irrefl_d k τ (it ▸ old_output hai)).elim
    · rcases (entry b i).mp hbi with hbi | ⟨hb, _⟩
      · exact (KP.mem_irrefl_d k τ (it ▸ old_output hbi)).elim
      · exact ha.trans hb.symm
  have surj : ∀ i, M.mem i σ → ∃ a, M.mem a C ∧ Rd_entry_d a i ρ := by
    intro i hi
    rcases (hστ i).mp hi with hi | eq
    · obtain ⟨a, ha, hai⟩ := rank.2.1.2 i hi
      exact ⟨a, old_inC ha, (entry a i).mpr (Or.inl hai)⟩
    · have it := Z.1.eq_of_same_members i τ eq
      exact ⟨β, beta_inC, (entry β i).mpr (Or.inr ⟨rfl, it⟩)⟩
  have bij : M.IsSetBijectionFromTo I ρ C σ :=
    ⟨⟨⟨⟨rel, func⟩, domain, total⟩, inj⟩, surj⟩
  have rankprop : ∀ a i, M.PairMember I a i ρ →
      ∀ j, M.mem j i ↔ ∃ v, M.mem v C ∧ M.mem v a ∧ M.PairMember I v j ρ := by
    intro a i ai j
    rcases (entry a i).mp ai with ai | ⟨rfl, rfl⟩
    · have haE := rank.2.1.1.1.input_mem_of_pairMember ai
      have haβ := ((cut a).mp haE).2
      constructor
      · intro hj
        obtain ⟨v, hvE, hva, hvj⟩ := (rank.2.2 a i ai j).mp hj
        exact ⟨v, old_inC hvE, hva, (entry v j).mpr (Or.inl hvj)⟩
      · rintro ⟨v, hvC, hva, hvj⟩
        have hvE : M.mem v E := (cut v).mpr
          ⟨((hC v).mp hvC).1, oβ.transitive a haβ v hva⟩
        rcases (entry v j).mp hvj with hvj | ⟨vβ, _⟩
        · exact (rank.2.2 a i ai j).mpr ⟨v, hvE, hva, hvj⟩
        · exact (KP.mem_irrefl_d k β (oβ.transitive a haβ β (vβ ▸ hva))).elim
    · constructor
      · intro hj
        obtain ⟨v, hvE, hvj⟩ := rank.2.1.2 j hj
        exact ⟨v, old_inC hvE, ((cut v).mp hvE).2, (entry v j).mpr (Or.inl hvj)⟩
      · rintro ⟨v, hvC, hvβ, hvj⟩
        have hvE : M.mem v E := (cut v).mpr ⟨((hC v).mp hvC).1, hvβ⟩
        rcases (entry v j).mp hvj with hvj | ⟨vβ, _⟩
        · exact old_output hvj
        · subst v
          exact (KP.mem_irrefl_d k _ hvβ).elim
  exact ⟨δ, σ, ρ, C, hδY, hσY, hρY, hCY, hδβ, hστ, oσ, hC,
    oσ, ⟨bij, rankprop⟩⟩

/-- 初段末尾不在记录点集中时，规范秩图和高度原样保留。 -/
theoremₛ js_source_segment_rank_succ_gap_l
    (Z : M.Models ZF) {A α Y D β E τ r : M.Domain}
    (oa : M.IsOrdinal α) (hY : Ja_value_d A α Y)
    (hDY : M.mem D Y) (hβY : M.mem β Y) (hEY : M.mem E Y)
    (hτY : M.mem τ Y) (hrY : M.mem r Y) (oβ : M.IsOrdinal β)
    (cut : ∀ i, M.mem i E ↔ M.mem i D ∧ M.mem i β)
    (hβD : ¬ M.mem β D)
    (rank : Or_subset_rank_d (kp_pair_l (ZF.modelsKP Z)) E τ r) :
    ∃ δ C, M.mem δ Y ∧ M.mem C Y ∧ M.SuccessorOf δ β ∧
      M.mem τ Y ∧ M.mem r Y ∧
      (∀ i, M.mem i C ↔ M.mem i D ∧ M.mem i δ) ∧
      Or_subset_rank_d (kp_pair_l (ZF.modelsKP Z)) C τ r := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  have cl := (ja_value_closed_l K oa hY).1
  obtain_dep ⟨δ, _, hδβ⟩ := KP.ordinal_successor_l k oβ
  have hδY : M.mem δ Y := rd_succ_closed_l k cl hβY hδβ
  obtain_dep ⟨C, hCY, _, hC⟩ := js_source_segment_l Z oa hY hDY hδY
  have hCE : C = E := by
    apply Z.1.eq_of_same_members
    intro i
    rw [hC i, cut i]
    constructor
    · rintro ⟨hiD, hiδ⟩
      rcases (hδβ i).mp hiδ with hiβ | eq
      · exact ⟨hiD, hiβ⟩
      · have ib := Z.1.eq_of_same_members i β eq
        exact (hβD (ib ▸ hiD)).elim
    · rintro ⟨hiD, hiβ⟩
      exact ⟨hiD, (hδβ i).mpr (Or.inl hiβ)⟩
  refine ⟨δ, C, hδY, hCY, hδβ, hτY, hrY, hC, ?_⟩
  rw [hCE]
  exact rank

/-- 源内规范秩图加强现有消费者：所得共尾函数实际严格递增。 -/
theoremₛ js_jensen_record_strict_order_type_eq_of_rank_l
    (Z : M.Models ZF) {A α Y κ η s D τ r : M.Domain}
    (oa : M.IsOrdinal α) (hY : Ja_value_d A α Y)
    (hκY : M.mem κ Y) (hηY : M.mem η Y) (hsY : M.mem s Y) (hDY : M.mem D Y)
    (lim : M.IsLimitOrdinal η) (ko : M.IsOrdinal κ)
    (cf : Js_internal_cofinality_d Y κ η)
    (cs : Js_cofinal_map_d s κ η)
    (sub : M.MemberSubset D κ)
    (record : ∀ i, M.mem i D ↔ M.mem i κ ∧ Js_record_d s i η)
    (rank : Or_subset_rank_d (kp_pair_l (ZF.modelsKP Z)) D τ r)
    (hrY : M.mem r Y) :
    ∃ g, M.mem g Y ∧ Js_cofinal_map_d g τ η ∧
      M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) g τ η ∧ τ = κ := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let K := ZF.models_kpi_l Z
  have tr := ja_value_trans_l K hY
  have hτκ : M.MemberSubset τ κ := (or_subset_rank_below_l I Z ko sub rank).2
  have hτY : M.mem τ Y := by
    rcases KP.ordinal_trichotomy_l k rank.1 ko with heq | hlt | hgt
    · exact heq ▸ hκY
    · exact tr κ hκY τ hlt
    · exact (KP.mem_irrefl_d k κ (hτκ κ hgt)).elim
  obtain_dep ⟨e, heY, heb, hee⟩ :=
    js_jensen_inverse_bij_l Z oa hY hτY hDY hrY rank.2.1
  obtain_dep ⟨g, hgY, hgfn, hggraph⟩ :=
    js_jensen_compose_into_l Z oa hY hτY hDY hηY heY hsY (fn0_of_function_l k heb.1.1) cs.1 sub
  have hgcofinal : ∀ a, M.mem a η →
      ∃ j, M.mem j τ ∧ ∃ x, M.mem x η ∧ Rd_entry_d j x g ∧ M.mem a x := by
    intro a ha
    obtain_dep ⟨i, x, hiD, ix, ax⟩ := js_record_values_cofinal_l Z lim ko cs record a ha
    obtain_dep ⟨j, hjτ, je⟩ := heb.2 i hiD
    exact ⟨j, hjτ, x, (cs.1.bound_l ix).2, (hggraph j x).mpr ⟨i, je, ix⟩, ax⟩
  have hg : Js_cofinal_map_d g τ η := ⟨hgfn, hgcofinal⟩
  have hstrict : ∀ j, M.mem j τ → ∀ j', M.mem j' τ → M.mem j j' →
      ∀ x y, Rd_entry_d j x g → Rd_entry_d j' y g → M.mem x y := by
    intro j hj j' hj' hjj' x y hjx hj'y
    obtain ⟨i, hji, hix⟩ := (hggraph j x).mp hjx
    obtain ⟨i', hj'i', hi'y⟩ := (hggraph j' y).mp hj'y
    have hiD : M.mem i D := ((hee j i).mp hji).2.1
    have hi'D : M.mem i' D := ((hee j' i').mp hj'i').2.1
    have hri : M.PairMember I i j r := ((hee j i).mp hji).2.2
    have hri' : M.PairMember I i' j' r := ((hee j' i').mp hj'i').2.2
    obtain ⟨v, _, hvi', hvj⟩ := (rank.2.2 i' j' hri' j).mp hjj'
    have hvi : v = i := rank.2.1.1.2 v i j hvj hri
    subst v
    obtain ⟨_, z, _, hi'z, hmin⟩ := (record i').mp hi'D
    have yz := (fn0_function_l k cs.1).1.2 i' y z hi'y hi'z
    exact yz.symm ▸ hmin i hvi' x (cs.1.bound_l hix).2 hix
  have gFunction := fn0_function_l k hgfn
  have hgord : M.IsOrdinalValuedSequence I g τ :=
    ⟨⟨rank.1, gFunction.1, gFunction.2.1⟩, fun _ _ _ entry => lim.1.mem (gFunction.output_mem_of_pairMember entry)⟩
  have hgseq : M.IsCofinalOrdinalSequence I g τ η := by
    obtainₛ R, rr := ⟪ranₛ(g)⟫ via gFunction
    refine ⟨lim, ⟨hgord, hstrict⟩, ⟨lim.1, hgord, R, rr, ?_⟩,
      fun _ _ _ entry => gFunction.output_mem_of_pairMember entry⟩
    intro a
    refine ⟨fun ha => ?_, fun ⟨b, hb, hab⟩ => lim.1.transitive b
      (((rr b).mp hb).elim fun _ p => gFunction.output_mem_of_pairMember p) a hab⟩
    obtain_dep ⟨j, hjτ, b, hbη, hjb, hab⟩ := hg.2 a ha
    exact ⟨b, (rr b).mpr ⟨j, hjb⟩, hab⟩
  have heq : τ = κ := js_jensen_cofinal_length_eq_l Z ko rank.1 cf hτκ hgY hg
  exact ⟨g, hgY, hg, hgseq, heq⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
