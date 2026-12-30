import Conjectures.YesMetaSetTheory.JensenSteelTerminalSharedPairNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_StackSourceRecordEnumeration
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateOrdinalEnumeration
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateOrdinalCompression

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal

universe u
variable {M : Structure.{u}}

theoremₛ js_jensen_inverse_bij_l
    (Z : M.Models ZF) {A α Y C D f : M.Domain}
    (oa : M.IsOrdinal α) (hY : Ja_value_d A α Y)
    (hC : M.mem C Y) (hD : M.mem D Y) (hf : M.mem f Y)
    (hfb : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) f D C) :
    ∃ g, M.mem g Y ∧
      M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) g C D ∧
      ∀ c d, Rd_entry_d c d g ↔
        M.mem c C ∧ M.mem d D ∧ Rd_entry_d d c f := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let K := ZF.models_kpi_l Z
  have cl := (ja_value_closed_l K oa hY).1
  obtain_dep ⟨P, hPY, hP⟩ := ja_prod_l k cl hC hD
  let φ : Delta0UnarySchema 3 := {
    code := closedₛ Formula.existsMem (.bound 2) (Formula.existsMem (.bound 4)
      (.conj (kpair0_m (.bound 2) (.bound 0) (.bound 1))
        (rd_entry0_m (.bound 1) (.bound 0) (.bound 3))))
    delta0 := by
      rw [Definitional.ClosedFormula.erase_of_open]
      exact .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (rd_entry0_delta_l ..))) }
  let ρ : Env M 3 := ⟨Fin.cases f (Fin.cases D (fun _ => C)), fun _ => f⟩
  have params : ∀ i, M.mem (ρ.bound i) Y :=
    Fin.cases hf (Fin.cases hD (Fin.cases hC (fun j => j.elim0)))
  have read q : φ.toUnarySchema.denote ρ q ↔
      ∃ d, M.mem d D ∧ ∃ c, M.mem c C ∧
        KPair_d M q c d ∧ Rd_entry_d d c f := by
    simp only [φ, schema_read, Formula.satisfies_existsMem_iff,
      Formula.satisfies_conj_iff, kpair0_sat_l Z.1, rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨g, hgY, hg⟩ := ja_separation_l Z oa hY hPY φ ρ params
  have edge c d : Rd_entry_d c d g ↔
      M.mem c C ∧ M.mem d D ∧ Rd_entry_d d c f := by
    constructor
    · rintro ⟨q, kq, qg⟩
      obtain_dep ⟨qP, hread⟩ := (hg q).mp qg
      obtain_dep ⟨d', hd', c', hc', kp, hdc'⟩ := (read q).mp hread
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M kq kp
      exact ⟨hc', hd', hdc'⟩
    · rintro ⟨hc, hd, hdc⟩
      obtain_dep ⟨q, hq⟩ := I.total c d
      have qP : M.mem q P := (hP q).mpr ⟨c, hc, d, hd, hq⟩
      exact ⟨q, hq, (hg q).mpr ⟨qP, (read q).mpr ⟨d, hd, c, hc, hq, hdc⟩⟩⟩
  have total c (hc : M.mem c C) : ∃ d, M.mem d D ∧ Rd_entry_d c d g := by
    obtain_dep ⟨d, hd, hdf⟩ := hfb.2 c hc
    exact ⟨d, hd, (edge c d).mpr ⟨hc, hd, hdf⟩⟩
  have rel : M.IsSetRelation I g := fun q hq =>
    ((hP q).mp ((hg q).mp hq).1).elim fun c ⟨_, d, _, kq⟩ => ⟨c, d, kq⟩
  have func : ∀ c d e, Rd_entry_d c d g → Rd_entry_d c e g → d = e := by
    intro c d e hcd hce
    obtain_dep ⟨_, _, hdc⟩ := (edge c d).mp hcd
    obtain_dep ⟨_, _, hec⟩ := (edge c e).mp hce
    exact hfb.1.2 d e c hdc hec
  have domain : M.IsDomainOf I C g := fun c =>
    ⟨fun hc => (total c hc).imp fun _ h => h.2,
      fun ⟨d, hcd⟩ => ((edge c d).mp hcd).1⟩
  have inj : ∀ c c' d, Rd_entry_d c d g → Rd_entry_d c' d g → c = c' := by
    intro c c' d hcd hc'd
    obtain_dep ⟨_, _, hdc⟩ := (edge c d).mp hcd
    obtain_dep ⟨_, _, hdc'⟩ := (edge c' d).mp hc'd
    exact hfb.1.1.1.2 d c c' hdc hdc'
  have surj : ∀ d, M.mem d D → ∃ c, M.mem c C ∧ Rd_entry_d c d g := by
    intro d hd
    obtain_dep ⟨c, hc, hcf⟩ := hfb.1.1.2.2 d hd
    exact ⟨c, hc, (edge c d).mpr ⟨hc, hd, hcf⟩⟩
  have hginj : M.IsSetInjectionFromTo I g C D :=
    ⟨⟨⟨rel, func⟩, domain, total⟩, inj⟩
  exact ⟨g, hgY, ⟨hginj, surj⟩, edge⟩

theoremₛ js_jensen_compose_into_l
    (Z : M.Models ZF) {A α Y A' B C D f g : M.Domain}
    (oa : M.IsOrdinal α) (hY : Ja_value_d A α Y)
    (hA' : M.mem A' Y) (hB : M.mem B Y) (hD : M.mem D Y)
    (hf : M.mem f Y) (hg : M.mem g Y)
    (hff : Fn0_d A' B f) (hgg : Fn0_d C D g)
    (hBC : M.MemberSubset B C) :
    ∃ h, M.mem h Y ∧ Fn0_d A' D h ∧
      ∀ a d, Rd_entry_d a d h ↔
        ∃ b, Rd_entry_d a b f ∧ Rd_entry_d b d g := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let K := ZF.models_kpi_l Z
  have cl := (ja_value_closed_l K oa hY).1
  obtain_dep ⟨P, hPY, hP⟩ := ja_prod_l k cl hA' hD
  let φ : Delta0UnarySchema 5 := {
    code := closedₛ Formula.existsMem (.bound 4) (Formula.existsMem (.bound 6)
      (Formula.existsMem (.bound 5)
        (.conj (kpair0_m (.bound 3) (.bound 2) (.bound 1))
          (.conj (rd_entry0_m (.bound 2) (.bound 0) (.bound 4))
            (rd_entry0_m (.bound 0) (.bound 1) (.bound 5))))))
    delta0 := by
      rw [Definitional.ClosedFormula.erase_of_open]
      exact .existsMem _ (.existsMem _ (.existsMem _
        (.conj (kpair0_delta_l ..) (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))))) }
  let ρ : Env M 5 :=
    ⟨Fin.cases f (Fin.cases g (Fin.cases B (Fin.cases A' (fun _ => D)))), fun _ => f⟩
  have params : ∀ i, M.mem (ρ.bound i) Y :=
    Fin.cases hf (Fin.cases hg (Fin.cases hB (Fin.cases hA' (Fin.cases hD (fun j => j.elim0)))))
  have read q : φ.toUnarySchema.denote ρ q ↔
      ∃ a, M.mem a A' ∧ ∃ d, M.mem d D ∧ ∃ b, M.mem b B ∧
        KPair_d M q a d ∧ Rd_entry_d a b f ∧ Rd_entry_d b d g := by
    simp only [φ, schema_read, Formula.satisfies_existsMem_iff,
      Formula.satisfies_conj_iff, kpair0_sat_l Z.1, rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨h, hhY, hh⟩ := ja_separation_l Z oa hY hPY φ ρ params
  have edge a d : Rd_entry_d a d h ↔
      ∃ b, Rd_entry_d a b f ∧ Rd_entry_d b d g := by
    constructor
    · rintro ⟨q, kq, qh⟩
      obtain_dep ⟨qP, hread⟩ := (hh q).mp qh
      obtain_dep ⟨a', ha', d', hd', b, hb, kp, hab, hbd'⟩ := (read q).mp hread
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M kq kp
      exact ⟨b, hab, hbd'⟩
    · rintro ⟨b, hab, hbd⟩
      obtain_dep ⟨q, hq⟩ := I.total a d
      have qP : M.mem q P := (hP q).mpr ⟨a, (hff.bound_l hab).1, d, (hgg.bound_l hbd).2, hq⟩
      exact ⟨q, hq, (hh q).mpr ⟨qP, (read q).mpr
        ⟨a, (hff.bound_l hab).1, d, (hgg.bound_l hbd).2, b, (hff.bound_l hab).2, hq, hab, hbd⟩⟩⟩
  have total a (ha : M.mem a A') : ∃ d, M.mem d D ∧ Rd_entry_d a d h := by
    obtain_dep ⟨b, hb, hab⟩ := hff.2.1 a ha
    obtain_dep ⟨d, hd, hbd⟩ := hgg.2.1 b (hBC b hb)
    exact ⟨d, hd, (edge a d).mpr ⟨b, hab, hbd⟩⟩
  have rel : M.IsSetRelation I h := fun q hq =>
    ((hP q).mp ((hh q).mp hq).1).elim fun a ⟨_, d, _, kq⟩ => ⟨a, d, kq⟩
  have func : ∀ a d e, Rd_entry_d a d h → Rd_entry_d a e h → d = e := by
    intro a d e had hae
    obtain_dep ⟨b, hab, hbd⟩ := (edge a d).mp had
    obtain_dep ⟨c, hac, hce⟩ := (edge a e).mp hae
    have bc := (fn0_function_l k hff).1.2 a b c hab hac
    subst c
    exact (fn0_function_l k hgg).1.2 b d e hbd hce
  have domain : M.IsDomainOf I A' h := fun a =>
    ⟨fun ha => (total a ha).imp fun _ h => h.2,
      fun ⟨d, had⟩ => by
        obtain_dep ⟨b, hab, _⟩ := (edge a d).mp had
        exact (hff.bound_l hab).1⟩
  have hfn : Fn0_d A' D h :=
    fn0_of_function_l k ⟨⟨rel, func⟩, domain, total⟩
  exact ⟨h, hhY, hfn, edge⟩

theoremₛ js_jensen_cofinal_length_eq_l
    (Z : M.Models ZF) {X κ η ν g : M.Domain}
    (ko : M.IsOrdinal κ) (lo : M.IsOrdinal ν)
    (cf : Js_internal_cofinality_d X κ η)
    (hνκ : M.MemberSubset ν κ) (hgX : M.mem g X)
    (hg : Js_cofinal_map_d g ν η) : ν = κ := by
  let k := ZF.modelsKP Z
  have hnot : ¬ M.mem ν κ := fun h => cf.least ν g h hgX hg
  rcases KP.ordinal_trichotomy_l k lo ko with heq | hlt | hgt
  · exact heq
  · exact (hnot hlt).elim
  · exact (KP.mem_irrefl_d k κ (hνκ κ hgt)).elim

theoremₛ js_jensen_record_order_type_eq_of_rank_l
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
    ∃ g, M.mem g Y ∧ Js_cofinal_map_d g τ η ∧ τ = κ := by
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
  obtain_dep ⟨e, heY, heb, _⟩ :=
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
  have heq : τ = κ := js_jensen_cofinal_length_eq_l Z ko rank.1 cf hτκ hgY hg
  exact ⟨g, hgY, hg, heq⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
