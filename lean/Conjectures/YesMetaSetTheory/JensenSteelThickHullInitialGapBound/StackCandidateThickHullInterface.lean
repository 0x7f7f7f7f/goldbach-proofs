import Conjectures.YesMetaSetTheory.JensenSteelThickHullInitialGapBound.StackCandidateThickness
import Conjectures.YesMetaSetTheory.JensenSteelThickHullIntersectionCollapse.ThickHullDef

/-! # §§4.9--4.24 的厚性壳接口草稿

这个接口只装配现有的 comparison-last 候选滤子和 ThickHullDef 的壳迹。
它记录能交给后续 Def^W/坍塌消费者的实际对象。稳定性和普遍性仍需
独立的模型层假设，不能由本接口单独推出。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal Ideal LargeCardinal Stacking

universe u
variable {M : Structure.{u}} (C : M.Models ZFC)

/-- 把 comparison-last 的厚集滤子接到同一栈的厚壳迹。

`L` 是候选比较给出的 allowed 集，`F` 是所有 `L`-厚集的实际滤子。
由 `N ∈ F` 读出整个候选载体是厚的，再调用 `js_thick_hull_trace_l`
得到后续 Def^W 消费者所需的交壳、强厚细化和短段精确迹。
-/
theoremₛ js_stack_candidate_last_thick_hull_interface_l
    {ω Ω len T Q J lastCode lastRel N n θ G B X η P R Y ζ S D
      κ τ critical μ D₀ K : M.Domain}
    (hw : M.IsOmega ω) (diagram : It_diagram_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω len T Q J)
    (lastRow : Rd_entry_d Ω lastCode Q) (lastTag : KPair_d M lastCode N lastRel)
    (lastLevel : Ja_value_d G n N) (lastHeight : Ra_height_d θ N)
    (reflected : Js_stack_candidate_reflection_d (ZFC.models_zf_l C) ω Ω Q θ G B X η P R)
    (nextReflected : Js_stack_candidate_reflection_d (ZFC.models_zf_l C) ω Ω Q θ G B Y ζ S D)
    (above : M.mem η ζ)
    (hcf : M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) κ θ) (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) τ)
    (ωΩ : M.mem ω Ω) (τΩ : M.mem τ Ω) (Ωκ : M.MemberSubset Ω κ)
    (pairN : ∀ a b, M.mem a N → M.mem b N → ∃ p, M.mem p N ∧ Pair_d M p a b)
    (forbidden : ∀ μ, M.mem μ critical → ¬ M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) τ μ)
    (relativeExists :
      ∀ (hxN : M.TransitiveSet N) (nxN : Nonempty {x // M.mem x N})
        η (hη : M.mem η θ), M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) τ η →
        ∃ μ : (rt_model_l N nxN).Domain,
          (rt_model_l N nxN).IsCofinality (rt_pair_l hxN nxN (ZFC.models_zf_l C).1 pairN) μ
            ⟨η, ((lastHeight η).mp hη).1⟩)
    (μΩ : M.mem μ Ω) (insideμ : M.MemberSubset μ N)
    (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) K D₀ N) :
    ∃ L F U Q₀ Γ H,
      M.TransitiveSet N ∧ M.MemberSubset θ N ∧ M.mem X N ∧ M.mem η θ ∧
      Je_seq_passive_cut_d G η P ∧ Js_stack_top_rows_d G η R ∧
      (∀ A, M.mem A F ↔ Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) N θ τ L A) ∧
      (∀ A, M.mem A F ↔ M.MemberSubset A N ∧
        ∃ V, Js_tau_club_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) θ τ V ∧ M.MemberSubset V A) ∧
      FilterZF.IsFilter_d (ℳ := M) N F ∧ FilterZF.Proper_d (ℳ := M) F ∧
      Ed_complete_d Ω N F ∧
      (∀ A, M.mem A U ↔ Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) N θ τ L A) ∧
      (∀ x, M.mem x Q₀ ↔ Js_thick_def_member_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω N T K U x) ∧
      Fc_closed_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω T K Q₀ ∧ Js_strong_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) θ τ L Γ ∧
      M.MemberSubset Γ N ∧ Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω N T K Γ H ∧
      (∀ x, M.mem x μ → (M.mem x H ↔ M.mem x Q₀)) := by
  obtain ⟨L, F, transN, insideθ, xN, ηθ, passive, topRows, filterSpec, clubSpec,
    filter, proper, complete⟩ :=
    js_stack_candidate_last_thick_filter_l C hw diagram lastRow lastTag lastLevel lastHeight
      reflected nextReflected above hcf regular ωΩ τΩ Ωκ pairN forbidden relativeExists
  have top : Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) N θ τ L N := (filterSpec N).mp filter.2.1
  obtain ⟨U, Q₀, Γ, H, U_spec, Q_spec, closedQ, strong, ΓN, hull, trace⟩ :=
    js_thick_hull_trace_l C hw hcf regular ωΩ τΩ Ωκ insideθ top top μΩ insideμ graph
  exact ⟨L, F, U, Q₀, Γ, H, transN, insideθ, xN, ηθ, passive, topRows,
    filterSpec, clubSpec, filter, proper, complete, U_spec, Q_spec, closedQ, strong,
    ΓN, hull, trace⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
