import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroFilterExtension.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickHullGapIndexedSupportCollection
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.SourceProjection

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)

private theoremₛ js_thick_hull_support_row_value_l
    {ω ν L X B c d j a U : M.Domain}
    (inside : M.MemberSubset B X)
    (map : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω d c B X j)
    (hrow : Js_support_row_d ν L X j a U) :
    Es_value_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) j ν L a U := by
  obtain ⟨n, D, D', P, ha, hD, hjD, haD', hUX, hP, readU⟩ := hrow
  have hMeasure : Ed_filter_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) j a D U := by
    intro T
    constructor
    · intro hTU
      obtain ⟨hTP, T', hTT', haT'⟩ := (readU T).mp hTU
      exact ⟨((hP T).mp hTP).2, T', hTT', haT'⟩
    · rintro ⟨hsub, T', hTT', haT'⟩
      have hTX : M.mem T X := inside T (map.1.1.input_mem_of_pairMember hTT')
      exact (readU T).mpr ⟨(hP T).mpr ⟨hTX, hsub⟩, T', hTT', haT'⟩
  exact ⟨n, D, ha, hD, hMeasure⟩

private theoremₛ js_thick_hull_family_rows_graph_l
    {ω ν L X B c d j S F rows : M.Domain}
    (inside : M.MemberSubset B X)
    (map : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω d c B X j)
    (hF : Es_family_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) j ν L S F)
    (hread : ∀ a U, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a U rows ↔ M.mem a S ∧
      Js_support_row_d ν L X j a U)
    (hcover : ∀ a U, Rd_entry_d a U F → ∃ W, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a W rows) :
    ∀ a U, Rd_entry_d a U F ↔ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a U rows := by
  intro a U
  constructor
  · intro haU
    obtain ⟨haS, hValue⟩ := (hF.2.2 a U).mp haU
    obtain ⟨W, hW⟩ := hcover a U haU
    have hRowW := ((hread a W).mp hW).2
    have hEq : U = W := es_value_unique_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V).1 hValue
      (js_thick_hull_support_row_value_l V inside map hRowW)
    subst W
    exact (hread a U).mpr ⟨haS, hRowW⟩
  · intro haU
    obtain ⟨haS, hRow⟩ := (hread a U).mp haU
    exact (hF.2.2 a U).mpr ⟨haS, js_thick_hull_support_row_value_l V inside map hRow⟩

theoremₛ js_thick_hull_extender_family_from_collapse_l
    {ω ν image K K' X B R R' c d j L S hull Fc : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω ν K X R)
    (target : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω ν K' B R')
    (modelX : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R) (modelB : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) d B R')
    (inside : M.MemberSubset B X) (hν : M.IsOrdinal ν)
    (collapse : Mc_iso_d hull B Fc)
    (hullProperty : ∀ A, M.mem A X → M.MemberSubset A ν →
      ∃ a, M.mem a hull ∧ Rd_entry_d a A Fc)
    (map : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω d c B X j) (hνj : Rd_entry_d ν image j)
    (fixedBelow : ∀ α, M.mem α ν → Rd_entry_d α α j)
    (hL : M.MemberSubset L image)
    (powerSet : ∀ A, M.mem A X → ∃ Q, M.mem Q X ∧
      ∀ C, M.mem C Q ↔ M.MemberSubset C A)
    (hS : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω L S) (hSY : M.MemberSubset S X) :
    ∃ F rows,
      Es_family_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) j ν L S F ∧
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) rows S X ∧
      (∀ a U, Rd_entry_d a U F ↔ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a U rows) ∧
      (∀ a U, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a U rows ↔ M.mem a S ∧
        Js_support_row_d ν L X j a U) ∧
      Ec_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω ν L X rows := by
  obtain ⟨F, hF⟩ := es_family_exists_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) source.omega hS j ν
  obtain ⟨rows, hrows, hread, hcover, hcoherent⟩ :=
    js_thick_hull_indexed_support_collection_l (F := F) V source target modelX modelB
      inside hν collapse hullProperty map hνj fixedBelow hL powerSet hS hSY hF
  exact ⟨F, rows, hF, hrows,
    js_thick_hull_family_rows_graph_l V inside map hF hread hcover, hread, hcoherent⟩

private theoremₛ js_thick_hull_inverse_seed_mem_local_power_l
    {ω ν image K X R K' B R' c d j L n D D' a : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω ν K X R)
    (target : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω ν K' B R')
    (modelX : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R) (modelB : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) d B R')
    (map : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω d c B X j)
    (fixedBelow : ∀ α, M.mem α ν → Rd_entry_d α α j)
    (hνj : Rd_entry_d ν image j) (hL : M.MemberSubset L image)
    (hn : M.mem n ω) (ha : Fn0_d n L a) (haX : M.mem a X)
    (hD : Ep_space_d ν n D) (hjD : Rd_entry_d D D' j) :
    M.mem a D' := by
  obtainₛ empty, hEmpty := ⟪∅[M]⟫
  have emb : Spred_emb_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω B empty X empty j :=
    ⟨d, R', c, R, modelB.empty_pred_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) hEmpty, modelX.empty_pred_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) hEmpty, map⟩
  have hnFix : Rd_entry_d n n j := fixedBelow n (source.below n hn)
  exact es_seed_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) target.omega emb target.transitive source.transitive
    hnFix hνj hjD hD hL haX ha

private theoremₛ js_thick_hull_measure_row_local_power_l
    {ω ν image K K' X B R R' c d j L n D a U hull Fc : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω ν K X R)
    (target : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω ν K' B R')
    (modelX : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R) (modelB : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) d B R')
    (inside : M.MemberSubset B X) (hν : M.IsOrdinal ν)
    (collapse : Mc_iso_d hull B Fc)
    (hullProperty : ∀ A, M.mem A X → M.MemberSubset A ν →
      ∃ a, M.mem a hull ∧ Rd_entry_d a A Fc)
    (map : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω d c B X j) (hνj : Rd_entry_d ν image j)
    (fixedBelow : ∀ α, M.mem α ν → Rd_entry_d α α j)
    (hL : M.MemberSubset L image)
    (powers : ∀ n D, M.mem n ω → Ep_space_d ν n D →
      ∃ P Q, M.mem P X ∧ M.mem Q X ∧
        (∀ C, M.mem C P ↔ M.MemberSubset C D) ∧
        (∀ C, M.mem C Q ↔ M.MemberSubset C P))
    (hn : M.mem n ω) (ha : Fn0_d n L a) (haX : M.mem a X)
    (hD : Ep_space_d ν n D) (hU : Ed_filter_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) j a D U) :
    M.mem U X ∧ Js_support_row_d ν L X j a U := by
  have unaryCover (A : M.Domain) (hAX : M.mem A X) (hAν : M.MemberSubset A ν) :
      M.mem A B := by
    obtain ⟨pre, _, hpre⟩ := hullProperty A hAX hAν
    exact (collapse.function.bound_l hpre).2
  have cover : Ea_subset_d ω ν X B :=
    ea_subset_cover_l (ZFC.models_zf_l V) source target hν unaryCover (fun _ _ _ _ _ _ hA => inside _ hA)
  have hDX := source.space_mem_l (ZFC.models_zf_l V) hn hD
  have hDB := cover n D D hn hD (fun _ h => h) hDX
  obtain ⟨D', _, hjD⟩ := map.1.1.2.2 D hDB
  have haD' : M.mem a D' :=
    js_thick_hull_inverse_seed_mem_local_power_l V source target modelX modelB map
      fixedBelow hνj hL hn ha haX hD hjD
  obtain ⟨P, Q, hPX, hQX, hPsubset, hQsubset⟩ := powers n D hn hD
  have hP : ∀ T, M.mem T P ↔ M.mem T X ∧ M.MemberSubset T D := by
    intro T
    exact (hPsubset T).trans
      ⟨fun hsub => ⟨source.transitive P hPX T ((hPsubset T).mpr hsub), hsub⟩,
        fun h => h.2⟩
  have readU : ∀ T, M.mem T U ↔ M.mem T P ∧
      ∃ T', Rd_entry_d T T' j ∧ M.mem a T' := by
    intro T
    constructor
    · intro hTU
      obtain ⟨hsub, T', hTT', haT'⟩ := (hU T).mp hTU
      exact ⟨(hPsubset T).mpr hsub, T', hTT', haT'⟩
    · rintro ⟨hTP, T', hTT', haT'⟩
      exact (hU T).mpr ⟨(hPsubset T).mp hTP, T', hTT', haT'⟩
  have hUQ : M.mem U Q := (hQsubset U).mpr (fun T hT => ((readU T).mp hT).1)
  have hUX : M.mem U X := source.transitive Q hQX U hUQ
  exact ⟨hUX, n, D, D', P, ha, hD, hjD, haD', hUX, hP, readU⟩

private theoremₛ js_thick_hull_support_row_local_power_l
    {ω ν image K K' X B R R' c d j L S n a hull Fc : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω ν K X R)
    (target : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω ν K' B R')
    (modelX : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R) (modelB : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) d B R')
    (inside : M.MemberSubset B X) (hν : M.IsOrdinal ν)
    (collapse : Mc_iso_d hull B Fc)
    (hullProperty : ∀ A, M.mem A X → M.MemberSubset A ν →
      ∃ a, M.mem a hull ∧ Rd_entry_d a A Fc)
    (map : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω d c B X j) (hνj : Rd_entry_d ν image j)
    (fixedBelow : ∀ α, M.mem α ν → Rd_entry_d α α j)
    (hL : M.MemberSubset L image)
    (powers : ∀ n D, M.mem n ω → Ep_space_d ν n D →
      ∃ P Q, M.mem P X ∧ M.mem Q X ∧
        (∀ C, M.mem C P ↔ M.MemberSubset C D) ∧
        (∀ C, M.mem C Q ↔ M.MemberSubset C P))
    (hSY : M.MemberSubset S X)
    (hn : M.mem n ω) (ha : Fn0_d n L a) (haS : M.mem a S) :
    ∃ U, M.mem U X ∧ Js_support_row_d ν L X j a U := by
  obtain ⟨D, _, hD⟩ := source.space_l (ZFC.models_zf_l V) hn
  obtain ⟨U, hU⟩ := ed_filter_exists_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) j a D
  exact ⟨U, js_thick_hull_measure_row_local_power_l V source target modelX modelB inside hν
    collapse hullProperty map hνj fixedBelow hL powers hn ha (hSY a haS) hD hU⟩

theoremₛ js_thick_hull_extender_family_from_collapse_local_power_l
    {ω ν image K K' X B R R' c d j L S hull Fc : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω ν K X R)
    (target : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω ν K' B R')
    (modelX : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R) (modelB : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) d B R')
    (inside : M.MemberSubset B X) (hν : M.IsOrdinal ν)
    (collapse : Mc_iso_d hull B Fc)
    (hullProperty : ∀ A, M.mem A X → M.MemberSubset A ν →
      ∃ a, M.mem a hull ∧ Rd_entry_d a A Fc)
    (map : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω d c B X j) (hνj : Rd_entry_d ν image j)
    (fixedBelow : ∀ α, M.mem α ν → Rd_entry_d α α j)
    (hL : M.MemberSubset L image)
    (powers : ∀ n D, M.mem n ω → Ep_space_d ν n D →
      ∃ P Q, M.mem P X ∧ M.mem Q X ∧
        (∀ C, M.mem C P ↔ M.MemberSubset C D) ∧
        (∀ C, M.mem C Q ↔ M.MemberSubset C P))
    (hS : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω L S) (hSY : M.MemberSubset S X) :
    ∃ F rows,
      Es_family_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) j ν L S F ∧
      M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) rows S X ∧
      (∀ a U, Rd_entry_d a U F ↔ M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a U rows) ∧
      (∀ a U, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a U rows ↔ M.mem a S ∧
        Js_support_row_d ν L X j a U) ∧
      Ec_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω ν L X rows := by
  obtain ⟨F, hF⟩ := es_family_exists_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) source.omega hS j ν
  have rowValue : ∀ a, M.mem a S → ∃ U, M.mem U X ∧ Js_support_row_d ν L X j a U := by
    intro a haS
    obtain ⟨n, hn, ha⟩ := (hS a).mp haS
    exact js_thick_hull_support_row_local_power_l V source target modelX modelB inside hν
      collapse hullProperty map hνj fixedBelow hL powers hSY hn
      (fn0_of_function_l (ZF.modelsKP (ZFC.models_zf_l V)) ha) haS
  obtainₛ rows, fn, read :=
    ⟪a ∈ S ↦ U ∈ X | Js_support_row_d(ν, L, X, j, a, U)⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  case unique =>
    intro a _ U W rowU rowW
    exact es_value_unique_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V).1 (js_thick_hull_support_row_value_l V inside map rowU)
      (js_thick_hull_support_row_value_l V inside map rowW)
  case bound =>
    intro _ _ _ h
    obtain ⟨_, _, _, _, _, _, _, _, hUX, _, _⟩ := h
    exact hUX
  have hcover : ∀ a U, Rd_entry_d a U F → ∃ W, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a W rows := by
    intro a U haU
    obtain ⟨haS, hValue⟩ := (hF.2.2 a U).mp haU
    obtain ⟨W, _, hW⟩ := fn.2.2 a haS
    have hRowW := ((read a W).mp hW).2
    have hEq : U = W := es_value_unique_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V).1 hValue
      (js_thick_hull_support_row_value_l V inside map hRowW)
    subst W
    exact ⟨U, hW⟩
  have unaryCover (A : M.Domain) (hAX : M.mem A X) (hAν : M.MemberSubset A ν) :
      M.mem A B := by
    obtain ⟨pre, _, hpre⟩ := hullProperty A hAX hAν
    exact (collapse.function.bound_l hpre).2
  have cover : Ea_subset_d ω ν X B :=
    ea_subset_cover_l (ZFC.models_zf_l V) source target hν unaryCover (fun _ _ _ _ _ _ hA => inside _ hA)
  refine ⟨F, rows, hF, fn,
    js_thick_hull_family_rows_graph_l V inside map hF read hcover, ?_, ?_⟩
  · intro a U
    exact read a U
  · intro m n q a b U W A hm hn hAX hq ha hab haW hbU hAD
    obtain ⟨n', H, H', Q, _haFn, spaceH, hjH, haH', _hWX, hQ, readW⟩ :=
      ((read a W).mp haW).2
    obtain ⟨m', D, D', P, _hbFn, spaceD, hjD, hbD', _hUX, hP, readU⟩ :=
      ((read b U).mp hbU).2
    have sameN := _haFn.domain_eq_l (ZFC.models_zf_l V).1 ha
    subst n'
    have sameM := _hbFn.domain_eq_l (ZFC.models_zf_l V).1 hab.1
    subst m'
    have hA : M.mem A P := (hP A).mpr
      ⟨hAX, fun t ht => (spaceD t).mpr (hAD t ht)⟩
    obtain ⟨_, _, C, _, _, _, _, _, _, pull, coherence⟩ :=
      js_thick_hull_derived_finite_support_projection_l V source target modelX modelB inside
        cover map hνj hL hm hn hq hab spaceD spaceH hjD hjH haH' hbD'
        hP hQ readU readW hA
    exact ⟨C, pull, coherence⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
