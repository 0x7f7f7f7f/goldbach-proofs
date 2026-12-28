import YesMetaZFC.Model.SetTheory.Reflection.SkolemSyntax
import YesMetaZFC.Model.SetTheory.Internal.TarskiVaught
import Conjectures.YesMetaSetTheory.JensenSteelMitchellBoundedSkolemFormula.ThickHullGapTermDefinability

theorem Conjectures.YesMetaSetTheory.JensenSteelMitchellBoundedSkolemFormula :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (ZC : M.Models YesMetaZFC.SetTheory.ZFC),
  let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l ZC
  let Kp := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l Kp
  let Row := fun x y f : M.Domain => YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y f
  let TermValue := fun ω T K term e d y : M.Domain =>
    ∃ n P s p zero, M.mem n ω ∧ M.IsSetFunctionFromTo I s n P ∧
      (∀ x, ¬ M.mem x zero) ∧
      (∀ i x, Row i x s ↔ i = zero ∧ x = e ∨ ∃ j, M.SuccessorOf i j ∧ Row j x d) ∧
      M.mem term T ∧ YesMetaZFC.SetTheory.KPair_d M p term s ∧ Row p y K
  let MemberCode := fun ω source X C A index : M.Domain =>
    ∃ formula, M.mem formula C ∧
    ∀ f, M.IsSetFunctionFromTo I f ω X → ∀ x g, M.mem x X → YesMetaZFC.SetTheory.Internal.Senv_update_d I f index x g →
      (YesMetaZFC.SetTheory.Internal.Satisfies_d I ω source formula g ↔ M.mem x A)
  ∀ {ω Ω source X u C S T₀ D₀ K₀ T ν A c d term lower upper J boundedSet : M.Domain}
    (hω : M.IsOmega ω) (hΩ : M.IsOrdinal Ω)
    (ΩX : M.MemberSubset Ω X) (νΩ : M.mem ν Ω)
    (skolem : YesMetaZFC.SetTheory.Internal.Ssk_d I ω source X u C S T₀ D₀ K₀)
    (tv : YesMetaZFC.SetTheory.Internal.Stv_d I ω source X C J)
    (bounded : ∀ x, M.mem x boundedSet ↔
      M.mem x lower ∧ ∃ y, TermValue ω T K₀ term x d y ∧ M.mem lower y ∧ M.mem y upper)
    (memberCode : ∀ index, M.mem index ω → MemberCode ω source X C boundedSet index)
    (hullSubset : M.MemberSubset J X)
    (hcν : M.mem c ν) (finite : ∃ n, M.mem n ω ∧ YesMetaZFC.SetTheory.InnerModel.Fn0_d n A d)
    (termAt : TermValue ω T K₀ term c d ν)
    (hLowerν : M.mem lower ν) (hcLower : M.mem c lower) (hνUpper : M.mem ν upper)
    (hLowerJ : M.mem lower J) (hUpperJ : M.mem upper J)
    (paramsJ : ∀ i x, Row i x d → M.mem x J),
    ∃ e y, M.mem e J ∧ M.mem e lower ∧ M.mem lower y ∧ M.mem y upper ∧
      TermValue ω T K₀ term e d y := by
  intro M ZC Z Kp I Row TermValue MemberCode ω Ω source X u C S T₀ D₀ K₀ T ν A c d term lower upper J boundedSet
  intro hω hΩ ΩX νΩ skolem tv bounded memberCode hullSubset hcν finite termAt hLowerν hcLower hνUpper hLowerJ hUpperJ paramsJ
  have same : boundedSet = YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_gap_single_rule_bounded_set ZC ω source X u K₀ T term d lower upper :=
    Z.1.eq_of_same_members _ _ fun x => (bounded x).trans
      ((YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_gap_single_rule_bounded_set_read_l ZC x).trans
        (YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_gap_single_rule_relation_iff_l ZC skolem)).symm
  exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_gap_skolem_witness_of_tv_single_rule_l ZC hω hΩ ΩX νΩ skolem tv (same ▸ memberCode)
    hullSubset hcν finite termAt hLowerν hcLower hνUpper hLowerJ hUpperJ paramsJ
