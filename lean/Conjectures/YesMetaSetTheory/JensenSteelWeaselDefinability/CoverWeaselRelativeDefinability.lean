import Conjectures.YesMetaSetTheory.JensenSteelWeaselDefinability.CoverWeaselDefinability
import Conjectures.YesMetaSetTheory.JensenSteelRelativeUltrapowerFromReflection.RelativeReflectionHullClosure
import Conjectures.YesMetaSetTheory.JensenSteelUltrapowerCofinalityBound.RelativeUltrapowerCofinality

/-! # 相对超幂的共尾度例外

Jensen–Steel 5.15 的像点情形。两条图分别是原反射壳的逆坍塌 π 和
由 π 派生的实际相对超幂图。用 5.12 的原超幂连续性搬运背景共尾列。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 对实际相对超幂中的像点，允许的背景共尾度例外由反射壳的条件闭性推出。
    否则沿相对超幂图搬运厚种子生成的带参数原壳。 -/
theoremₛ js_weasel_def_relative_ultrapower_image_l
    {ω μ μ' pool X R N V A B π H κ κ' L slots F c d Y S j σ
      U U' labels keys sequences eval targetKeys targetEval α α' γ : M.Domain}
    {phalanxUnstable : Prop}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ pool X R) (sourceCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (targetCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (nTrans : M.TransitiveSet N) (vTrans : M.TransitiveSet V)
    (reflection : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω N A V B π) (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) N π κ κ')
    (range : M.IsRangeOf (kp_pair_l (ZF.modelsKP Z)) H π)
    (hullInputs : ∀ ν, M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) ν γ → M.mem ν σ →
      Ec_closed_d ν H ∧ ∀ a, (a = ν ∨ M.mem a ν) → M.mem a H)
    (πμ : Rd_entry_d μ μ' π) (supports : M.MemberSubset L μ')
    (slotV : M.MemberSubset slots V) (derived : Es_family_d (kp_pair_l (ZF.modelsKP Z)) π μ L slots F)
    (rud : Rd_closed_d N) (oσ : M.IsOrdinal σ) (μσ : M.mem μ σ)
    (agree : Ea_subset_d ω μ X N) (family : Em_source_d ω μ L X F)
    (actual : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω μ L F c d j) (point : Rd_entry_d α α' j)
    (sourceSeeds : ∀ Γ, M.mem Γ U → M.MemberSubset Γ X)
    (refineSeed : ∀ Γ, M.mem Γ U' →
      ∃ Δ Γ', M.mem Δ U ∧ M.MemberSubset Γ' Γ ∧ Ev_image_d (kp_pair_l (ZF.modelsKP Z)) j Δ Γ')
    (sourceGraph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) eval keys X)
    (targetGraph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) targetEval targetKeys Y)
    (tupleSpace : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω X sequences) (tableDomain : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) keys labels sequences)
    (rows : Js_hull_rows_d (kp_pair_l (ZF.modelsKP Z)) ω X Y labels eval targetEval j)
    (previous : Js_weasel_def_at_d (kp_pair_l (ZF.modelsKP Z)) ω X labels eval U α ∨
      phalanxUnstable ∧ ∃ ν, M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) ν γ ∧ M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) ν α) :
    Js_weasel_def_at_d (kp_pair_l (ZF.modelsKP Z)) ω Y labels targetEval U' α' ∨
      phalanxUnstable ∧ ∃ ν, M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) ν γ ∧ M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) ν α' := by
  have arrow := actual.elementary_l Z sourceCode.1 targetCode.1
  rcases previous with definable | ⟨unstable, ν, γcf, αcf⟩
  · exact Or.inl (js_weasel_def_iteration_image_l Z source.omega source.transitive
      sourceCode targetCode arrow point sourceSeeds refineSeed
      sourceGraph targetGraph tupleSpace tableDomain rows definable)
  · have closedBelow (low : M.mem ν σ) : Ec_closed_d ν N ∧ M.mem ν κ := by
      obtain_dep ⟨closed, contains⟩ := hullInputs ν γcf low
      exact js_relative_reflected_hull_closure_l Z source.omega nTrans vTrans reflection crit range
        γcf.isCardinal.1 contains closed
    obtain_dep ⟨T, cofinal, exactImage⟩ := js_relative_ultrapower_continuous_l Z source sourceCode
      nTrans vTrans reflection crit πμ supports slotV derived rud oσ μσ closedBelow agree
      αcf family actual point
    have continuous y (hy : M.mem y α') : ∃ x z, M.mem x α ∧ Rd_entry_d x z j ∧ M.mem y z := by
      obtain_dep ⟨z, hz, yz⟩ := (cofinal.2.2 y).mp hy
      obtain_dep ⟨x, hx, xz⟩ := (exactImage z).mp hz
      exact ⟨x, z, hx, xz, yz⟩
    obtain_dep ⟨s, seq⟩ := αcf.hasCofinalSequence
    have targetTrans := actual.transitive_l Z targetCode.1
    have cf := (js_collapsing_iteration_ambient_cofinality_l Z source.omega source.transitive
      targetTrans sourceCode targetCode arrow point αcf seq continuous).1
    exact Or.inr ⟨unstable, ν, γcf, cf⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
