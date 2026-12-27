import Conjectures.YesMetaSetTheory.JensenSteelComparisonCommonExtenderRestriction.CoverComparisonCoordinates
import YesMetaZFC.Model.SetTheory.Source.Field

/-! # 比较中原扩张子的源内限制

对截点以下的每个有限支撑收集原分量与源集合的交。所得实际函数图
保留源内测度和协调律。相同测试集判定使两个这样的函数图外延相等。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private set_predicate Js_cover_trace_row_d / js_cover_trace_row_m (X F a V) in M :=
  ⟪∃ U, Rd_entry_d(a, U, F) ∧ (∀ A, A ∈ V ↔ A ∈ X ∧ A ∈ U)⟫

/-- 图的支撑按共同长度截取，每个分量只保留原施加源中的测试集。 -/
theoremₛ js_cover_source_extender_restrict_l {ω κ K X R L θ F H : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (supports : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω θ H)
    (below : M.MemberSubset θ L) (family : Em_source_d ω κ L X F) (coherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X F) :
    ∃ G, M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) G ∧ Em_source_d ω κ θ X G ∧ Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ θ X G ∧
      ∀ a V, Rd_entry_d a V G ↔ M.mem a H ∧ ∃ U, Rd_entry_d a U F ∧
        ∀ A, M.mem A V ↔ M.mem A X ∧ M.mem A U := by
  let kp := ZF.modelsKP Z
  obtainₛ P, power := ⟪𝒫(X)⟫
  let ρ : Env M 2 := ⟨Fin.cases F (fun _ => X), fun _ => X⟩
  let φ : BinarySchema 2 := { code := closedₛ js_cover_trace_row_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have sat a V : φ.denote ρ a V ↔ Js_cover_trace_row_d X F a V := readₛ js_cover_trace_row_sat_l Z.1 ..
  obtain_dep ⟨G, fn, graph⟩ := ZF.exists_setFunctionFromTo_of_denote Z (kp_pair_l (ZF.modelsKP Z)) φ ρ (source := H) (target := P)
    (fun a ha => by
      obtain_dep ⟨n, hn, f⟩ := (supports a).mp ha
      obtain_dep ⟨U, au⟩ := family.total n a hn ((fn0_of_function_l kp f).mono_target_l below)
      obtainₛ V, trace := ⟪A ∈ X | A ∈ U⟫
      exact ⟨V, (sat a V).mpr ⟨U, au, trace⟩⟩)
    (fun a _ V W hV hW => by
      obtain_dep ⟨U, au, traceV⟩ := (sat a V).mp hV
      obtain_dep ⟨U', au', traceW⟩ := (sat a W).mp hW
      have same := family.function a U U' au au'
      subst U'
      exact Z.1.eq_of_same_members V W (fun A => (traceV A).trans (traceW A).symm))
    (fun a V _ hV => by
      obtain_dep ⟨_, _, trace⟩ := (sat a V).mp hV
      exact (power V).mpr (fun A hA => ((trace A).mp hA).1))
  have rows a V : Rd_entry_d a V G ↔ M.mem a H ∧ ∃ U, Rd_entry_d a U F ∧
      ∀ A, M.mem A V ↔ M.mem A X ∧ M.mem A U := (graph a V).trans (and_congr_right fun _ => sat a V)
  refine ⟨G, fn.1, ⟨?_, fn.1.2, ?_⟩, ?_, rows⟩
  · intro n a hn ha
    exact (fn.2.2 a ((supports a).mpr ⟨n, hn, fn0_function_l kp ha⟩)).imp (fun _ h => h.2)
  · intro a V av
    obtain_dep ⟨haH, U, au, trace⟩ := (rows a V).mp av
    obtain_dep ⟨n, hn, f⟩ := (supports a).mp haH
    obtain_dep ⟨D, hDX, hD⟩ := source.space_l Z hn
    obtain_dep ⟨c, model⟩ := source.code
    have ha := fn0_of_function_l kp f
    have raw := family.at_l Z.1 au (ha.mono_target_l below) hD
    obtain_dep ⟨Q, W, relative, measure, readW⟩ := sc_source_ultrafilter_l (kp_pair_l (ZF.modelsKP Z)) Z source.omega source.transitive
      model source.theory hDX raw
    have eq : W = V := Z.1.eq_of_same_members W V fun A => (readW A).trans ⟨
      fun ⟨hQ, hU⟩ => (trace A).mpr ⟨((relative A).mp hQ).1, hU⟩,
      fun hV => by
        obtain ⟨hAX, hU⟩ := (trace A).mp hV
        exact ⟨(relative A).mpr ⟨hAX, raw.base.bounds A hU⟩, hU⟩⟩
    exact ⟨n, D, hn, ha, hD, eq ▸ measure.source_l relative⟩
  · intro m n q a b U V A hm hn hAX hq ha hb av bu hA
    obtain_dep ⟨_, V₀, av₀, traceV⟩ := (rows a V).mp av
    obtain_dep ⟨_, U₀, bu₀, traceU⟩ := (rows b U).mp bu
    obtain_dep ⟨D, _, hD⟩ := source.space_l Z hm
    obtain_dep ⟨E, _, hE⟩ := source.space_l Z hn
    obtain_dep ⟨B, hBX, _, pull⟩ := js_cover_reindexed_test_l Z source hm hn hq hD hE hAX
    obtain_dep ⟨C, readC, measured⟩ := coherent m n q a b U₀ V₀ A hm hn hAX hq (ha.mono_target_l below)
      (cp0_mono_l below hb) av₀ bu₀ hA
    have eq := Z.1.eq_of_same_members C B (fun s => (readC s).trans (pull s).symm)
    subst C
    exact ⟨B, pull, ((traceV B).trans (and_iff_right hBX)).trans
      (measured.trans ((traceU A).trans (and_iff_right hAX)).symm)⟩

/-- 由全部源内测试集的判定一致构造两条腿在共同长度处的同一张实际扩张子限制。 -/
theoremₛ js_cover_common_source_extender_l {ω κ K X R θ L L' F F' : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (below : M.MemberSubset θ L) (below' : M.MemberSubset θ L')
    (left : Em_source_d ω κ L X F) (right : Em_source_d ω κ L' X F')
    (leftCoherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ L X F) (rightCoherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ L' X F')
    (agree : ∀ n a U W D, M.mem n ω → Fn0_d n θ a → Ep_space_d κ n D →
      Rd_entry_d a U F → Rd_entry_d a W F' →
      ∀ A, M.mem A X → M.MemberSubset A D → (M.mem A U ↔ M.mem A W)) :
    ∃ H G, Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω θ H ∧ M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) G ∧ Em_source_d ω κ θ X G ∧ Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ θ X G ∧
      (∀ a V, Rd_entry_d a V G ↔ M.mem a H ∧ ∃ U, Rd_entry_d a U F ∧
        ∀ A, M.mem A V ↔ M.mem A X ∧ M.mem A U) ∧
      ∀ a V, Rd_entry_d a V G ↔ M.mem a H ∧ ∃ W, Rd_entry_d a W F' ∧
        ∀ A, M.mem A V ↔ M.mem A X ∧ M.mem A W := by
  let kp := ZF.modelsKP Z
  obtain_dep ⟨H, supports⟩ := ZF.fseq_space_exists_l (kp_pair_l (ZF.modelsKP Z)) Z source.omega θ
  obtain_dep ⟨G, fn, family, coherent, rows⟩ := js_cover_source_extender_restrict_l Z source supports below left leftCoherent
  obtain_dep ⟨G', fn', _, _, rows'⟩ := js_cover_source_extender_restrict_l Z source supports below' right rightCoherent
  have eq : G = G' := by
    apply fn.1.eq_of_pairMember_iff Z.1 fn'.1
    intro a V
    change Rd_entry_d a V G ↔ Rd_entry_d a V G'
    rw [rows a V, rows' a V]
    refine and_congr_right fun haH => ?_
    obtain_dep ⟨n, hn, f⟩ := (supports a).mp haH
    obtain_dep ⟨D, _, hD⟩ := source.space_l Z hn
    have fa := fn0_of_function_l kp f
    obtain_dep ⟨U, au⟩ := left.total n a hn (fa.mono_target_l below)
    obtain_dep ⟨W, aw⟩ := right.total n a hn (fa.mono_target_l below')
    have l := left.at_l Z.1 au (fa.mono_target_l below) hD
    have r := right.at_l Z.1 aw (fa.mono_target_l below') hD
    have trace A : M.mem A X ∧ M.mem A U ↔ M.mem A X ∧ M.mem A W := by
      refine ⟨fun ⟨hAX, hU⟩ => ⟨hAX, ?_⟩, fun ⟨hAX, hW⟩ => ⟨hAX, ?_⟩⟩
      · exact (agree n a U W D hn fa hD au aw A hAX (l.base.bounds A hU)).mp hU
      · exact (agree n a U W D hn fa hD au aw A hAX (r.base.bounds A hW)).mpr hW
    constructor
    · rintro ⟨U₀, au₀, spec⟩
      have same := left.function a U₀ U au₀ au
      subst U₀
      exact ⟨W, aw, fun A => (spec A).trans (trace A)⟩
    · rintro ⟨W₀, aw₀, spec⟩
      have same := right.function a W₀ W aw₀ aw
      subst W₀
      exact ⟨U, au, fun A => (spec A).trans (trace A).symm⟩
  exact ⟨H, G, supports, fn, family, coherent, rows, eq.symm ▸ rows'⟩

/-- 原图属于传递所属模型且在有限幂上同施加源一致时，源内迹就是原分量。 -/
theoremₛ js_cover_original_extender_restriction_l {ω κ L X O F H G : M.Domain}
    (owner : M.TransitiveSet O) (owned : M.mem F O)
    (agree : Ea_agree_d ω κ O X) (family : Em_source_d ω κ L X F)
    (graph : M.IsSetRelation (kp_pair_l (ZF.modelsKP Z)) G)
    (rows : ∀ a V, Rd_entry_d a V G ↔ M.mem a H ∧ ∃ U, Rd_entry_d a U F ∧
      ∀ A, M.mem A V ↔ M.mem A X ∧ M.mem A U) :
    M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) G F H := by
  have sourceMember {a U : M.Domain} (au : Rd_entry_d a U F) {A : M.Domain}
      (hA : M.mem A U) : M.mem A X := by
    obtain_dep ⟨n, D, hn, _, hD, filter⟩ := family.measure a U au
    exact (agree n D A hn hD (filter.base.bounds A hA)).mp
      (owner U (rd_entry_transitive_l owner owned au).2 A hA)
  refine ⟨graph, fun a V => (rows a V).trans (and_congr_right fun _ => ?_)⟩
  constructor
  · rintro ⟨U, au, read⟩
    have eq : U = V := Z.1.eq_of_same_members U V fun A =>
      ((read A).trans ⟨And.right, fun hA => ⟨sourceMember au hA, hA⟩⟩).symm
    exact eq ▸ au
  · intro av
    exact ⟨V, av, fun A => ⟨fun hA => ⟨sourceMember av hA, hA⟩, And.right⟩⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
