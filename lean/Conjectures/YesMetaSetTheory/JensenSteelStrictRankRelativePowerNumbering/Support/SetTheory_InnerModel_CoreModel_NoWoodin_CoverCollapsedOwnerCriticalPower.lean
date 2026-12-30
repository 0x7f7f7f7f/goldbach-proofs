import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverCollapsedOwnerPowerNumbering
import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverOwnerFirstDisagreementRankNumberings

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {host : Structure.{u}} (ambient : host.Models ZFC)

noncomputable def Sc_coded_hull_power_numbering_d
    (I : kpair_convention_l.Interpretation host)
    (hull rel length power numbering : host.Domain) : Prop :=
  (∃ indices values, host.IsSetBijectionFromTo I numbering indices values) ∧
  (∀ input output, Rd_entry_d input output numbering →
    host.mem input hull ∧ Rd_entry_d input length rel ∧
    host.mem output hull ∧ Rd_entry_d output power rel) ∧
  (∀ input, host.mem input hull → Rd_entry_d input length rel →
    ∃ output, host.mem output hull ∧ Rd_entry_d output power rel ∧
      Rd_entry_d input output numbering) ∧
  (∀ output, host.mem output hull → Rd_entry_d output power rel →
    ∃ input, host.mem input hull ∧ Rd_entry_d input length rel ∧
      Rd_entry_d input output numbering)

theoremₛ js_cover_owner_power_numbering_to_collapse_of_coded_hull_l
    {ω μ cover sourceSet sourceRel hull rel base length power numbering
      collapsed graph base' length' power' : host.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) ω μ cover sourceSet sourceRel)
    (iso : Wc_iso_d hull rel collapsed graph)
    (hullMem : host.mem hull sourceSet) (relMem : host.mem rel sourceSet)
    (lengthMem : host.mem length sourceSet) (powerMem : host.mem power sourceSet)
    (hb : Rd_entry_d base base' graph) (hl : Rd_entry_d length length' graph)
    (hp : Rd_entry_d power power' graph)
    (relative : ∀ node, host.mem node hull →
      (Rd_entry_d node power rel ↔ ∀ element, host.mem element hull →
        Rd_entry_d element node rel → Rd_entry_d element base rel))
    (numberingMem : host.mem numbering sourceSet)
    (hullNumber : Sc_coded_hull_power_numbering_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) hull rel length power numbering)
    (graphMem : host.mem graph sourceSet)
    (length'Mem : host.mem length' sourceSet) (power'Mem : host.mem power' sourceSet) :
    ∃ transported, host.mem transported sourceSet ∧
      host.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) transported length' power' ∧
      Source_d collapsed base' power' := by
  obtain_dep ⟨indices₀, values₀, number₀⟩ := hullNumber.1
  obtain_dep ⟨_, model⟩ := source.code
  let indexEnv : Env host 3 :=
    ⟨Fin.cases rel (Fin.cases length (fun _ => hull)), fun _ => hull⟩
  let indexFormula : UnarySchema 3 := {
    code := closedₛ (rd_entry0_m .newest ((.bound 1 : Term 3).weaken) ((.bound 0 : Term 3).weaken)) }
  have readIndex element : indexFormula.denote indexEnv element ↔
      Rd_entry_d element length rel := by
    simp only [indexFormula, schema_eval, rd_entry0_sat_l (ZFC.models_zf_l ambient).1,
      Definitional.Term.eval_newest, Definitional.Term.eval_weaken]
    rfl
  obtain_dep ⟨indices, indicesMem, indexSpec⟩ :=
    sc_separate_source_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) (ZFC.models_zf_l ambient) source.omega source.transitive model source.theory
      indexFormula
      (by
        simp only [schema_read, indexFormula]
        exact rd_entry0_delta_l ..)
      indexEnv (Fin.cases relMem (Fin.cases lengthMem (fun _ => hullMem))) hullMem
  have indexSet element : host.mem element indices ↔
      host.mem element hull ∧ Rd_entry_d element length rel :=
    (indexSpec element).trans (and_congr_right fun _ => readIndex element)
  let valueEnv : Env host 3 :=
    ⟨Fin.cases rel (Fin.cases power (fun _ => hull)), fun _ => hull⟩
  let valueFormula : UnarySchema 3 := {
    code := closedₛ (rd_entry0_m .newest ((.bound 1 : Term 3).weaken) ((.bound 0 : Term 3).weaken)) }
  have readValue element : valueFormula.denote valueEnv element ↔
      Rd_entry_d element power rel := by
    simp only [valueFormula, schema_eval, rd_entry0_sat_l (ZFC.models_zf_l ambient).1,
      Definitional.Term.eval_newest, Definitional.Term.eval_weaken]
    rfl
  obtain_dep ⟨values, valuesMem, valueSpec⟩ :=
    sc_separate_source_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) (ZFC.models_zf_l ambient) source.omega source.transitive model source.theory
      valueFormula
      (by
        simp only [schema_read, valueFormula]
        exact rd_entry0_delta_l ..)
      valueEnv (Fin.cases relMem (Fin.cases powerMem (fun _ => hullMem))) hullMem
  have valueSet element : host.mem element values ↔
      host.mem element hull ∧ Rd_entry_d element power rel :=
    (valueSpec element).trans (and_congr_right fun _ => readValue element)
  have indexForward element (elementMem : host.mem element indices₀) :
      host.mem element indices := by
    obtain_dep ⟨image, _, edge⟩ := number₀.1.1.2.2 element elementMem
    have edgeSpec := hullNumber.2.1 element image edge
    exact (indexSet element).mpr ⟨edgeSpec.1, edgeSpec.2.1⟩
  have indexBackward element (elementMem : host.mem element indices) :
      host.mem element indices₀ := by
    obtain_dep ⟨elementHull, elementLength⟩ := (indexSet element).mp elementMem
    obtain_dep ⟨image, _, _, edge⟩ :=
      hullNumber.2.2.1 element elementHull elementLength
    exact ((fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l ambient)) number₀.1.1).bound_l edge).1
  have valueForward element (elementMem : host.mem element values₀) :
      host.mem element values := by
    obtain_dep ⟨input, _, edge⟩ := number₀.2 element elementMem
    have edgeSpec := hullNumber.2.1 input element edge
    exact (valueSet element).mpr ⟨edgeSpec.2.2.1, edgeSpec.2.2.2⟩
  have valueBackward element (elementMem : host.mem element values) :
      host.mem element values₀ := by
    obtain_dep ⟨elementHull, elementPower⟩ := (valueSet element).mp elementMem
    obtain_dep ⟨input, _, _, edge⟩ :=
      hullNumber.2.2.2 element elementHull elementPower
    exact ((fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l ambient)) number₀.1.1).bound_l edge).2
  have indicesEq : indices₀ = indices :=
    (ZFC.models_zf_l ambient).1.eq_of_same_members indices₀ indices fun element =>
      ⟨indexForward element, indexBackward element⟩
  have valuesEq : values₀ = values :=
    (ZFC.models_zf_l ambient).1.eq_of_same_members values₀ values fun element =>
      ⟨valueForward element, valueBackward element⟩
  subst indices₀
  subst values₀
  obtain_dep ⟨transported, transportedMem, bijection, collapsedPower, _⟩ :=
    js_cover_owner_power_numbering_to_collapse_l ambient source iso hb hl hp relative
    indexSet valueSet number₀ graphMem numberingMem indicesMem valuesMem length'Mem power'Mem
  exact ⟨transported, transportedMem, bijection, collapsedPower⟩

theoremₛ js_cover_owner_short_extender_code_return_of_collapsed_power_numbering_l
    {ω κ K K' O R L F μ n a θ B H T g W S c d j χ χ'
      hull rel base length power numbering collapsed graph length' power' : host.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) ω ω K O R) (root : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) ω μ K' W S)
    (rootModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) c W S) (ownerModel : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) d O R)
    (compare : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) ω c d W O j) (critical : Wd_crit_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) W j χ χ')
    (iso : Wc_iso_d hull rel collapsed graph)
    (hullMem : host.mem hull W) (relMem : host.mem rel W)
    (lengthMem : host.mem length W) (powerMem : host.mem power W)
    (hb : Rd_entry_d base μ graph) (hl : Rd_entry_d length length' graph)
    (hp : Rd_entry_d power power' graph)
    (relative : ∀ node, host.mem node hull →
      (Rd_entry_d node power rel ↔ ∀ element, host.mem element hull →
        Rd_entry_d element node rel → Rd_entry_d element base rel))
    (numberingMem : host.mem numbering W)
    (hullNumber : Sc_coded_hull_power_numbering_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) hull rel length power numbering)
    (graphMem : host.mem graph W)
    (length'Mem : host.mem length' W) (power'Mem : host.mem power' W)
    (hμχ : host.mem μ χ) (hβχ : host.mem length' χ)
    (collapsedSubset : host.MemberSubset collapsed W)
    (cover : ∀ element, host.mem element W → host.MemberSubset element μ →
      host.mem element collapsed)
    (locality : It_local_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) ω O R κ L F)
    (hn : host.mem n ω) (support : Fn0_d n L a) (succ : host.SuccessorOf θ μ)
    (cut : ∀ element, host.mem element B ↔ host.mem element L ∧
      (host.mem element θ ∨ ∃ index, Rd_entry_d index element a))
    (space : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) ω B H)
    (hBO : host.mem B O) (hHO : host.mem H O) (hμL : host.mem μ L)
    (hωμ : host.MemberSubset ω μ)
    (hTO : host.mem T O) (hgO : host.mem g O) (idxT : Sc_index_d μ T g) :
    ∃ C e D, host.mem C W ∧ host.mem C O ∧ Rd_entry_d C C j ∧
      host.mem e O ∧ host.mem D O ∧ host.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) D H T ∧
      host.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ambient))) e D μ ∧ host.MemberSubset C μ ∧
      ∀ index, host.mem index C ↔ host.mem index μ ∧
        ∃ pair left right original,
          host.mem pair D ∧ KPair_d host pair left right ∧
          host.mem left H ∧ host.mem right T ∧
          Rd_entry_d left original F ∧ host.mem right original ∧
          Rd_entry_d pair index e := by
  obtain_dep ⟨transported, transportedMem, bijection, collapsedPower⟩ :=
    js_cover_owner_power_numbering_to_collapse_of_coded_hull_l ambient root iso
      hullMem relMem lengthMem powerMem hb hl hp relative numberingMem hullNumber
      graphMem length'Mem power'Mem
  have power : Source_d W μ power' := by
    intro element
    constructor
    · intro elementMem
      obtain_dep ⟨elementCollapsed, elementBase⟩ := (collapsedPower element).mp elementMem
      exact ⟨collapsedSubset element elementCollapsed, elementBase⟩
    · rintro ⟨elementRoot, elementBase⟩
      exact (collapsedPower element).mpr ⟨cover element elementRoot elementBase, elementBase⟩
  exact js_cover_owner_short_extender_code_return_of_power_numbering_l (ZFC.models_zf_l ambient) owner
    root.transitive rootModel ownerModel compare critical hμχ hβχ power'Mem power
    transportedMem bijection.1.1 bijection.2 locality hn support succ cut space hBO hHO hμL
    hωμ hTO hgO idxT

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
