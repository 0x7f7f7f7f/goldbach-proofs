import Conjectures.YesMetaSetTheory.JensenSteelStackInComparisonLast.StackComparisonLast
import Conjectures.YesMetaSetTheory.JensenSteelThickHullInitialGapBound.StackThickness

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal Ideal LargeCardinal Stacking
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)

private theoremₛ js_stack_strict_candidate_of_higher_l
    {ω Ω len T Q J lastCode lastRel N n θ G B X η P R Y ζ S D : M.Domain}
    (hw : M.IsOmega ω) (diagram : It_diagram_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) ω len T Q J)
    (lastRow : Rd_entry_d Ω lastCode Q) (lastTag : KPair_d M lastCode N lastRel)
    (lastLevel : Ja_value_d G n N) (lastHeight : Ra_height_d θ N)
    (reflected : Js_stack_candidate_reflection_d (ZFC.models_zf_l C) ω Ω Q θ G B X η P R)
    (nextReflected : Js_stack_candidate_reflection_d (ZFC.models_zf_l C) ω Ω Q θ G B Y ζ S D)
    (above : M.mem η ζ) :
    M.mem X N ∧ M.mem η θ ∧ Je_seq_passive_cut_d G η P ∧ Js_stack_top_rows_d G η R := by
  have trN := ja_value_trans_l (ZF.models_kpi_l (ZFC.models_zf_l C)) lastLevel
  obtain_dep ⟨μ, oμ, cutμ⟩ := KP.ordinal_part_l (ZF.modelsKP (ZFC.models_zf_l C)) trN
  have oθ : M.IsOrdinal θ := ((ZFC.models_zf_l C).1.eq_of_same_members μ θ
    (fun i => (cutμ i).trans (lastHeight i).symm)) ▸ oμ
  rcases js_stack_candidate_in_comparison_last_l (ZFC.models_zf_l C) hw diagram lastRow lastTag reflected with
    same | proper
  · have below : M.mem η θ := by
      rcases js_stack_candidate_in_comparison_last_l (ZFC.models_zf_l C) hw diagram lastRow lastTag nextReflected with
        nextSame | nextProper
      · exact nextSame.2.1 ▸ above
      · exact oθ.transitive ζ nextProper.2.1 η above
    exact (KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l C)) θ (same.2.1 ▸ below)).elim
  · exact proper

theoremₛ js_stack_candidate_last_thick_filter_l
    {ω Ω len T Q J lastCode lastRel N n θ G B X η P R Y ζ S D
      κ τ critical : M.Domain}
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
            ⟨η, ((lastHeight η).mp hη).1⟩) :
    ∃ L F, M.TransitiveSet N ∧ M.MemberSubset θ N ∧
      M.mem X N ∧ M.mem η θ ∧ Je_seq_passive_cut_d G η P ∧ Js_stack_top_rows_d G η R ∧
      (∀ B, M.mem B F ↔ Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) N θ τ L B) ∧
      (∀ B, M.mem B F ↔ M.MemberSubset B N ∧
        ∃ Q, Js_tau_club_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) θ τ Q ∧ M.MemberSubset Q B) ∧
      FilterZF.IsFilter_d (ℳ := M) N F ∧ FilterZF.Proper_d (ℳ := M) F ∧ Ed_complete_d Ω N F := by
  have strict := js_stack_strict_candidate_of_higher_l C hw diagram lastRow lastTag
    lastLevel lastHeight reflected nextReflected above
  have hxN : M.TransitiveSet N := ja_value_trans_l (ZF.models_kpi_l (ZFC.models_zf_l C)) lastLevel
  have nxN : Nonempty {x // M.mem x N} := ⟨⟨X, strict.1⟩⟩
  have inside : M.MemberSubset θ N := fun η hη => ((lastHeight η).mp hη).1
  obtain ⟨L, F, _, spec, club, filter, proper, complete⟩ :=
    js_thick_filter_of_forbidden_criticals_l hxN nxN pairN C hw hcf regular ωΩ τΩ Ωκ
      inside forbidden (relativeExists hxN nxN)
  exact ⟨L, F, hxN, inside, strict.1, strict.2.1, strict.2.2.1, strict.2.2.2,
    spec, club, filter, proper, complete⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
