import Conjectures.YesMetaSetTheory.JensenSteelMitchellSkolemClosureWitness.ThickHullGapSkolemWitness
import Conjectures.YesMetaSetTheory.JensenSteelMitchellBoundedSkolemFormula.ThickHullGapTermDefinability
import YesMetaZFC.Model.SetTheory.Internal.Hereditary
import YesMetaZFC.Model.SetTheory.Reflection.SkolemSyntax
import Conjectures.YesMetaSetTheory.JensenSteelMitchellParameterProjectionWitness.ThickHullGapTermParameterProgram

theorem Conjectures.YesMetaSetTheory.JensenSteelMitchellParameterProjectionWitness :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (ZC : M.Models YesMetaZFC.SetTheory.ZFC),
  let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l ZC
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
  let Row := fun x y f : M.Domain => YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y f
  let V := ZC
  ∀ {ω Ω source X R u C S T₀ D₀ K₀ T D K ν A c d term lower upper J j p : M.Domain}
    (hω : M.IsOmega ω) (hΩ : M.IsOrdinal Ω)
    (ΩX : M.MemberSubset Ω X) (νΩ : M.mem ν Ω)
    (sourceModel : YesMetaZFC.SetTheory.Internal.Smem_d I source X R)
    (skolem : YesMetaZFC.SetTheory.Internal.Ssk_d I ω source X u C S T₀ D₀ K₀)
    (tv : YesMetaZFC.SetTheory.Internal.Stv_d I ω source X C J)
    (hullSubset : M.MemberSubset J X)
    (graph : M.IsSetFunctionFromTo I K D X)
    (parameterRow : Row j p d)
    (projection : ∀ x, M.mem x X → ∃ code, YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_gap_term_row_d I ω T K term x d p code ∧ ∀ code' y, YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_gap_term_row_d I ω T K term x d y code' → code' = code)
    (hcν : M.mem c ν) (finite : ∃ n, M.mem n ω ∧ YesMetaZFC.SetTheory.InnerModel.Fn0_d n A d)
    (termAt : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_gap_term_value_d V ω T K term c d ν)
    (hLowerν : M.mem lower ν) (hcLower : M.mem c lower) (hνUpper : M.mem ν upper)
    (hLowerJ : M.mem lower J) (hUpperJ : M.mem upper J)
    (paramsJ : ∀ i x, Row i x d → M.mem x J),
    ∃ e y, M.mem e J ∧ M.mem y J ∧ M.mem e lower ∧ M.mem lower y ∧
      M.mem y upper ∧ y = p ∧ YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_gap_term_value_d V ω T K term e d y ∧
      YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_gap_skolem_relation_d V ω T K term d lower upper e := by
  intro M ZC Z Kp I Row V ω Ω source X R u C S T₀ D₀ K₀ T D K ν A c d term lower upper J j p hω hΩ ΩX νΩ sourceModel skolem tv hullSubset graph parameterRow projection hcν finite termAt hLowerν hcLower hνUpper hLowerJ hUpperJ paramsJ
  exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_gap_projection_branch_witness_of_tv_l ZC hω hΩ ΩX νΩ sourceModel skolem tv hullSubset graph
    ⟨parameterRow, projection⟩ hcν finite termAt hLowerν hcLower hνUpper hLowerJ hUpperJ paramsJ
