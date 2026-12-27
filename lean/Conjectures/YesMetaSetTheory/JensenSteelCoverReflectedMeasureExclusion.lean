import YesMetaZFC.SetTheory.LargeCardinal.Extender.IndexedClosure
import Conjectures.YesMetaSetTheory.JensenSteelCoverReflectedMeasureExclusion.CoverReflectedCofinality
import Conjectures.YesMetaSetTheory.JensenSteelCoverReflectedMeasureExclusion.CoverReflectedMeasure

theorem Conjectures.YesMetaSetTheory.JensenSteelCoverReflectedMeasureExclusion :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  ∀ {ω Wbar W P c d R S i η₀ η ν N V A B π H κ κ' η' cut cut' : M.Domain}
      (hw : M.IsOmega ω)
      (tw : M.TransitiveSet W) (tp : M.TransitiveSet P)
      (cw : YesMetaZFC.SetTheory.Internal.Smem_d I c W R) (cp : YesMetaZFC.SetTheory.Internal.Smem_d I d P S) (iteration : YesMetaZFC.SetTheory.Internal.Smap_d I ω c d W P i)
      (initialImage : entry η₀ η i) (initialCf : M.IsCofinality I ν η₀)
      (iterationContinuous : ∀ y, M.mem y η →
        ∃ x z, M.mem x η₀ ∧ entry x z i ∧ M.mem y z)
      (tn : M.TransitiveSet N) (tv : M.TransitiveSet V)
      (emb : YesMetaZFC.SetTheory.Internal.Spred_emb_d I ω N A V B π) (crit : YesMetaZFC.SetTheory.LargeCardinal.Wd_crit_d I N π κ κ')
      (hull : M.IsRangeOf I H π)
      (contains : ∀ a, (a = ν ∨ M.mem a ν) → M.mem a H) (closed : YesMetaZFC.SetTheory.LargeCardinal.Ec_closed_d ν H)
      (tbar : M.TransitiveSet Wbar) (abar : YesMetaZFC.SetTheory.Internal.Sc_algebra_d Wbar) (aw : YesMetaZFC.SetTheory.Internal.Sc_algebra_d W)
      (weaselImage : entry Wbar W π) (reflectionImage : entry η η' π)
      (cutImage : entry cut cut' π) (low : M.mem η cut) (ηWbar : M.mem η Wbar)
      (stable : ∀ μ (μW : M.mem μ W), M.mem μ cut' → M.IsCofinality I ν μ →
        ¬ YesMetaZFC.SetTheory.LargeCardinal.Measurable_d (YesMetaZFC.SetTheory.Internal.rt_pair_l tw ⟨⟨μ, μW⟩⟩ Z.1 aw.pair) ⟨μ, μW⟩),
      ¬ YesMetaZFC.SetTheory.LargeCardinal.Measurable_d (YesMetaZFC.SetTheory.Internal.rt_pair_l tbar ⟨⟨η, ηWbar⟩⟩ Z.1 abar.pair) ⟨η, ηWbar⟩ := by
  intro M Z
  dsimp only
  intro ω Wbar W P c d R S i η₀ η ν N V A B π H κ κ' η' cut cut'
  intro hw tw tp cw cp iteration initialImage initialCf iterationContinuous
  intro tn tv emb crit hull contains closed tbar abar aw
  intro weaselImage reflectionImage cutImage low ηWbar stable
  exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_cover_reflected_measurable_excluded_l Z
    hw tw tp cw cp iteration initialImage initialCf iterationContinuous
    tn tv emb crit hull contains closed tbar abar aw
    weaselImage reflectionImage cutImage low ηWbar stable
