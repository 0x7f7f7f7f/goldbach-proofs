import YesMetaZFC.Model.SetTheory.Reflection.SkolemSyntax
import YesMetaZFC.Model.SetTheory.Internal.TarskiVaught
import YesMetaZFC.Model.SetTheory.Internal.Hereditary
import Conjectures.YesMetaSetTheory.JensenSteelMitchellParameterizedLowerWitness.ThickHullGapParameterizedFormula

theorem Conjectures.YesMetaSetTheory.JensenSteelMitchellParameterizedLowerWitness :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (ZC : M.Models YesMetaZFC.SetTheory.ZFC),
  let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l ZC
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
  let Row := fun x y f : M.Domain => YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y f
  ∀ {ω source X R C J n P d lower upper c : M.Domain}
    (hω : M.IsOmega ω)
    (sourceModel : YesMetaZFC.SetTheory.Internal.Smem_d I source X R)
    (codes : YesMetaZFC.SetTheory.Internal.Scode_d I ω C)
    (tv : YesMetaZFC.SetTheory.Internal.Stv_d I ω source X C J)
    (hullSubset : M.MemberSubset J X)
    (hnω : M.mem n ω) (params : YesMetaZFC.SetTheory.InnerModel.Fn0_d n P d)
    (paramsJ : ∀ i x, Row i x d → M.mem x J)
    (hLowerJ : M.mem lower J) (hUpperJ : M.mem upper J)
    (hcX : M.mem c X) (hcLower : M.mem c lower),
    ∃ e, M.mem e J ∧ M.mem e lower := by
  exact @YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_gap_parameterized_lower_witness_of_finite_tv_l
