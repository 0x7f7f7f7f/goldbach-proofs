import Conjectures.YesMetaSetTheory.JensenSteelMitchellSkolemClosureWitness.ThickHullGapSkolemWitness
import Conjectures.YesMetaSetTheory.JensenSteelMitchellBoundedSkolemFormula.ThickHullGapTermDefinability
import YesMetaZFC.Model.SetTheory.Internal.FiniteSource
import YesMetaZFC.Model.SetTheory.Reflection.SkolemSyntax
import Conjectures.YesMetaSetTheory.JensenSteelCompositeSkolemWitnessFromTermCode.ThickHullGapCompositeSkolemSyntax

theorem Conjectures.YesMetaSetTheory.JensenSteelCompositeSkolemWitnessFromTermCode :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (ZC : M.Models YesMetaZFC.SetTheory.ZFC),
  let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l ZC
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
  let Row := fun x y f : M.Domain => YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y f
  let V := ZC
  let TermRead := fun ω source X C J T K term P d lower upper : M.Domain =>
      ∀ n, M.mem n ω → YesMetaZFC.SetTheory.InnerModel.Fn0_d n P d →
    ∀ s bound index, YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_gap_formula_params_d n d lower upper s bound →
      M.mem bound index → M.mem index ω →
      ∃ witnessIndex code,
        M.mem index witnessIndex ∧ M.mem witnessIndex ω ∧ M.mem code C ∧
        ∀ f, YesMetaZFC.SetTheory.Internal.Senv_agree_d I bound s f → M.IsSetFunctionFromTo I f ω J →
          ∀ x g, M.mem x X → YesMetaZFC.SetTheory.Internal.Senv_update_d I f index x g →
            ∀ y h, M.mem y X → YesMetaZFC.SetTheory.Internal.Senv_update_d I g witnessIndex y h →
              (YesMetaZFC.SetTheory.Internal.Satisfies_d I ω source code h ↔
                ∃ p, YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_gap_term_row_d I ω T K term x d y p)
  ∀ {ω Ω source X R u C S T₀ D₀ K₀ T D K ν A c d term lower upper J : M.Domain}
    (hω : M.IsOmega ω) (hΩ : M.IsOrdinal Ω)
    (ΩX : M.MemberSubset Ω X) (νΩ : M.mem ν Ω)
    (sourceModel : YesMetaZFC.SetTheory.Internal.Smem_d I source X R)
    (skolem : YesMetaZFC.SetTheory.Internal.Ssk_d I ω source X u C S T₀ D₀ K₀)
    (tv : YesMetaZFC.SetTheory.Internal.Stv_d I ω source X C J)
    (rows : ∀ p y, M.PairMember I p y K₀ → M.PairMember I p y K)
    (hullSubset : M.MemberSubset J X)
    (termCode : TermRead ω source X C J T K₀ term A d lower upper)
    (hcν : M.mem c ν) (finite : ∃ n, M.mem n ω ∧ YesMetaZFC.SetTheory.InnerModel.Fn0_d n A d)
    (termAt : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_gap_term_value_d V ω T K₀ term c d ν)
    (hLowerν : M.mem lower ν) (hcLower : M.mem c lower) (hνUpper : M.mem ν upper)
    (hLowerJ : M.mem lower J) (hUpperJ : M.mem upper J)
    (paramsJ : ∀ i x, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i x d → M.mem x J),
    ∃ e y, M.mem e J ∧ M.mem e lower ∧ M.mem lower y ∧ M.mem y upper ∧
      YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_gap_term_value_d V ω T K term e d y := by
  exact @YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_gap_composite_skolem_witness_of_tv_l
