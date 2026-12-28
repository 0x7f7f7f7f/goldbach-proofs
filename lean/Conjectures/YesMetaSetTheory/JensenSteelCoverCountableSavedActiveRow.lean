import Conjectures.YesMetaSetTheory.JensenSteelCoverCommonCountableTests
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.StepSyntax
import Conjectures.YesMetaSetTheory.JensenSteelCoverCountableSavedActiveRow.CoverCountableBadTreeActiveRow
import Conjectures.YesMetaSetTheory.JensenSteelCoverCountableSavedActiveRow.MutualInductionSuccessor

theorem Conjectures.YesMetaSetTheory.JensenSteelCoverCountableSavedActiveRow :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let Entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let Fn := YesMetaZFC.SetTheory.InnerModel.Fn0_d (M := M)
  ∀ {ω K' T Q G E i s c X R Kowner p μ Λ F Wrow x₀ x₁ x₂ j₀ j₁ a x : M.Domain}
    (v : Fin 26 → M.Domain) (w : Fin 8 → M.Domain),
    YesMetaZFC.SetTheory.InnerModel.Rt_tuple_d w Wrow →
    (∀ b H y, Entry x₀ b j₀ → Entry x₁ H j₀ → Entry x₂ y j₁ → Fn (v 18) (v 24) H →
      ∃ w' : Fin 8 → M.Domain, ∃ U,
        YesMetaZFC.SetTheory.InnerModel.Rt_tuple_d w' Wrow ∧
        Entry x₂ y j₀ ∧ Entry b U H ∧
        (M.mem y U ↔ YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_countable_measure_upper_d K' v w')) →
    YesMetaZFC.SetTheory.LargeCardinal.It_step_d Z ω T Q G E i s →
    M.IsSetFunction I Q → M.IsSetFunction I E → Entry i c Q → Entry i p E →
    YesMetaZFC.SetTheory.Internal.Smem_d I c X R →
    YesMetaZFC.SetTheory.LargeCardinal.Ep_source_d I ω ω Kowner X R →
    YesMetaZFC.SetTheory.LargeCardinal.It_payload_d p μ Λ F →
    YesMetaZFC.SetTheory.Fseq_space_d I ω Λ (v 18) → M.IsRangeOf I (v 24) F →
    Entry x₀ a j₀ → Entry x₁ F j₀ → Entry x₂ x j₁ →
    ∃ k d b j U n D,
      YesMetaZFC.SetTheory.LargeCardinal.It_pred_d T k s ∧ Entry k d Q ∧ Entry s b Q ∧
      YesMetaZFC.SetTheory.LargeCardinal.It_map_d G k s j ∧
      YesMetaZFC.SetTheory.LargeCardinal.It_active_d Z ω c d b j p ∧
      Entry x₂ x j₀ ∧ Entry a U F ∧ M.mem n ω ∧ Fn n Λ a ∧
      YesMetaZFC.SetTheory.LargeCardinal.Ep_space_d μ n D ∧
      YesMetaZFC.SetTheory.FilterZF.Sf_ultra_d X D U ∧
      (M.mem x U ↔ YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_countable_measure_upper_d K' v w) := by
  intro M Z
  dsimp only
  intro ω K' T Q G E i s c X R Kowner p μ Λ F Wrow x₀ x₁ x₂ j₀ j₁ a x v w
    wpack measured step models moves ic ip model owner payload support range va vF vx
  have sameRow : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_countable_selected_measure_d
      x₀ x₁ x₂ j₀ j₁ (v 18) (v 24)
      (YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_countable_measure_upper_d K' v w) := by
    intro b H y vb vH vy family
    obtain ⟨w', U, wpack', overlap, component, truth⟩ := measured b H y vb vH vy family
    exact ⟨U, overlap, component, YesMetaZFC.SetTheory.InnerModel.rt_tuple_inj_l wpack' wpack ▸ truth⟩
  exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_cover_countable_active_step_test_l Z
    step models moves ic ip model owner payload support range sameRow va vF vx
