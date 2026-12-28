import YesMetaZFC.Model.SetTheory.Types.CanonicalSatisfaction
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFirstReduct
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSupportSections
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaSyntax
import YesMetaZFC.SetTheory.LargeCardinal.Extender.RawCoherence
import Conjectures.YesMetaSetTheory.JensenSteelPositiveRootSupportCodeInjection.CoverCountablePositiveRootMatrixMeasure

theorem Conjectures.YesMetaSetTheory.JensenSteelPositiveRootSupportCodeInjection :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
  let Row := fun x y f : M.Domain => YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y f
  ∀ {ω A α c C R ρ p β Y Q d S κ n D : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (level : YesMetaZFC.SetTheory.InnerModel.Ja_value_d A α C)
    (pred : YesMetaZFC.SetTheory.Internal.Spred_d I c C A R)
    (stage : YesMetaZFC.SetTheory.InnerModel.Ra_r1_d Kp ω A α c C ρ p β Y Q d S)
    (closed : YesMetaZFC.SetTheory.InnerModel.Ra_closed_d Q Y) (projectum : YesMetaZFC.SetTheory.InnerModel.Ra_pr1_d Kp ω c C ρ)
    (pC : M.mem p C) (generated : YesMetaZFC.SetTheory.InnerModel.Ra_r1_gen_d Kp ω c C ρ p)
    (κρ : M.mem κ ρ) (lim : M.IsLimitOrdinal κ)
    (nw : M.mem n ω) (space : YesMetaZFC.SetTheory.LargeCardinal.Ep_space_d κ n D)
    {m : Nat} {φ : YesMetaZFC.SetTheory.Definitional.Project.Formula 1 (m + 1)} (hφ : YesMetaZFC.SetTheory.InnerModel.Pr_sigma1_d φ) (cφ : φ.FreeClosed)
    (η : YesMetaZFC.SetTheory.Env (YesMetaZFC.SetTheory.Internal.smdl_structure_l I (R := R) pred.1.2.1) m),
    ∃ dY : M.mem D Y, ∃ e : M.Domain, M.mem e Y ∧ M.IsSetInjectionFromTo I e D κ ∧
      ∃ T : M.Domain, M.mem T Y ∧ ∀ x, M.mem x T ↔
        ∃ hx : M.mem x D, YesMetaZFC.SetTheory.Definitional.Project.Formula.satisfies
          (η.push ⟨x, YesMetaZFC.SetTheory.InnerModel.ja_value_trans_l (YesMetaZFC.SetTheory.ZF.models_kpi_l Z) level D (stage.initial D dY) x hx⟩) φ := by
  exact @YesMetaZFC.SetTheory.InnerModel.NoWoodin.Ra_r1_d.cover_positive_support_code_l
