import Conjectures.YesMetaSetTheory.JensenSteelThickHullInitialGapBound.StackCandidateThickHullInterface
import Conjectures.YesMetaSetTheory.JensenSteelThickHullInitialGapBound.ThickHullGap

/-! # 比较末模型中的厚壳遗漏点

Round 42 给出的强厚壳在短段 `μ` 上与定义壳交一致。在该壳的序数迹中
取最小遗漏点，再细化强厚种子以遗漏该点，并取得更高的最小遗漏点。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal Ideal LargeCardinal Stacking

universe u
variable {M : Structure.{u}} (C : M.Models ZFC)

/-- 在同一个比较末模型中，如果厚壳交的 `Ω` 迹有界，并且每个强厚壳在
`Ω` 中共尾，则 Round 42 壳的最小遗漏点 `b` 至少为 `μ`。将原种子严格
细化后，新壳遗漏 `b`，且在更高的最小遗漏点 `c` 以下与厚壳交一致。 -/
theoremₛ js_stack_candidate_last_thick_hull_gap_l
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
    (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) K D₀ N)
    (limit : M.IsLimitOrdinal Ω) (ΩN : M.MemberSubset Ω N) :
    ∃ L U Q₀ Γ H,
      (∀ A, M.mem A U ↔ Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) N θ τ L A) ∧
      FilterZF.IsFilter_d (ℳ := M) N U ∧ Ed_complete_d Ω N U ∧
      (∀ x, M.mem x Q₀ ↔ Js_thick_def_member_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω N T K U x) ∧
      Fc_closed_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω T K Q₀ ∧
      Js_strong_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) θ τ L Γ ∧
      Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω N T K Γ H ∧
      (∀ x, M.mem x μ → (M.mem x H ↔ M.mem x Q₀)) ∧
      (∀ g, M.mem g Ω →
        (∀ x, M.mem x Ω → M.mem x Q₀ → M.mem x g) →
        (∀ A H', Js_strong_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) θ τ L A →
          Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω N T K A H' →
          ∀ x, M.mem x Ω → ∃ y, (M.mem y Ω ∧ M.mem y H') ∧ M.mem x y) →
        ∃ b Γ' H' c,
          M.mem b Ω ∧ M.mem b H ∧ ¬ M.mem b Q₀ ∧ (μ = b ∨ M.mem μ b) ∧
          (∀ x, M.mem x Ω → M.mem x H → ¬ M.mem x Q₀ →
            (x = b ∨ M.mem b x)) ∧
          Js_strong_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) θ τ L Γ' ∧ M.MemberSubset Γ' Γ ∧
          ¬ M.MemberSubset Γ Γ' ∧ Fc_hull_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω N T K Γ' H' ∧
          M.MemberSubset H' H ∧ ¬ M.mem b H' ∧
          M.mem b c ∧ M.mem c Ω ∧ M.mem c H' ∧ ¬ M.mem c Q₀ ∧
          (∀ x, M.mem x Ω → M.mem x H' → ¬ M.mem x Q₀ →
            (x = c ∨ M.mem c x)) ∧
          (∀ x, M.mem x c → (M.mem x H' ↔ M.mem x Q₀))) := by
  obtain ⟨L, F, U, Q₀, Γ, H, _, insideθ, _, _, _, _,
    filterSpec, _, filter, _, complete, U_spec, Q_spec, closedQ,
    strong, ΓN, hull, trace⟩ :=
    js_stack_candidate_last_thick_hull_interface_l C hw diagram lastRow lastTag
      lastLevel lastHeight reflected nextReflected above hcf regular ωΩ τΩ Ωκ
      pairN forbidden relativeExists μΩ insideμ graph
  have sameFilter : F = U := C.1.eq_of_same_members F U
    (fun A => (filterSpec A).trans (U_spec A).symm)
  subst F
  have top : Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) N θ τ L N := (U_spec N).mp filter.2.1
  have baseThick : Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) N θ τ L Γ :=
    ⟨ΓN, Γ, strong, fun _ hx => hx⟩
  refine ⟨L, U, Q₀, Γ, H, U_spec, filter, complete, Q_spec, closedQ, strong,
    hull, trace, ?_⟩
  intro g gΩ bounded cofinal
  obtain_dep ⟨b, bΩ, bH, bOutside, first⟩ :=
    js_thick_hull_least_gap_l (ZFC.models_zf_l C) limit.1 gΩ bounded (cofinal Γ H strong hull)
  have μb : μ = b ∨ M.mem μ b := by
    rcases limit.1.compare_eq_l C.1 μΩ bΩ with eq | lt | gt
    · exact Or.inl eq
    · exact Or.inr lt
    · exact (bOutside ((trace b gt).mp bH)).elim
  obtain_dep ⟨Γ', H', c, strong', seedSubset, hull', hullSubset, bc, cΩ, cH,
    cOutside, first', trace'⟩ :=
    js_thick_hull_refine_gap_l C hw hcf regular ωΩ τΩ Ωκ insideθ top baseThick
      limit ΩN graph U_spec Q_spec hull bΩ gΩ bounded cofinal
  have bMissing : ¬ M.mem b H' := fun hb => bOutside ((trace' b bc).mp hb)
  have seedStrict : ¬ M.MemberSubset Γ Γ' := fun reverse =>
    bMissing (hull.2.2.2 H' (fun x hx => hull'.1 x (reverse x hx)) hull'.2.2.1 b bH)
  exact ⟨b, Γ', H', c, bΩ, bH, bOutside, μb, first, strong', seedSubset, seedStrict,
    hull', hullSubset, bMissing, bc, cΩ, cH, cOutside, first', trace'⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
