import Conjectures.YesMetaSetTheory.JensenSteelRelativeUltrapowerFromReflection.CollapsingIterationCofinality
import Conjectures.YesMetaSetTheory.JensenSteelRelativeUltrapowerFromReflection.RelativeReflectionHullClosure
import Conjectures.YesMetaSetTheory.JensenSteelRelativeUltrapowerCardinalBound.RelativeUltrapowerCofinality

/-! # 原反射壳给出相对超幂的最大基数界

Jensen–Steel 5.12 的 collapsing 情形。原连续迭代腿控制 `Pβ` 的背景
共尾度。超幂中若出现间隙，有限支撑使这个共尾度低于原阈值，因而恰好
触发反射壳的定长闭性和原索引段包含条件。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 用原 `W` 的背景共尾度和实际反射壳计算同一个 `Rβ` 的最大基数界。
    `iteration` 是原迭代腿，`π` 是另一个图，即原反射壳的坍塌逆图。 -/
theoremₛ js_relative_hull_ultrapower_cardinal_bound_l
    {ω μ μ' K X R N V A B π H κ κ' L slots F ν γ Γ c d Y S j σ Ω
      W Rw cw i γw : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R) (sourceCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (wTrans : M.TransitiveSet W) (wCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) cw W Rw)
    (iteration : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω cw c W X i) (wImage : Rd_entry_d γw γ i)
    (wCofinality : M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) ν γw)
    (continuous : ∀ b, M.mem b γ → ∃ a z, M.mem a γw ∧ Rd_entry_d a z i ∧ M.mem b z)
    (targetCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (actual : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω μ L F c d j)
    (nTrans : M.TransitiveSet N) (vTrans : M.TransitiveSet V)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω N A V B π) (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) N π κ κ')
    (hull : M.IsRangeOf (kp_pair_l (ZF.modelsKP Z)) H π)
    (hullInputs : M.mem ν σ → Ec_closed_d ν H ∧
      ∀ a, (a = ν ∨ M.mem a ν) → M.mem a H)
    (πμ : Rd_entry_d μ μ' π) (supports : M.MemberSubset L μ')
    (slotV : M.MemberSubset slots V) (derived : Es_family_d (kp_pair_l (ZF.modelsKP Z)) π μ L slots F)
    (algebra : Sc_algebra_d N) (rud : Rd_closed_d N)
    (oσ : M.IsOrdinal σ) (μσ : M.mem μ σ)
    (agree : Ea_subset_d ω μ X N) (family : Em_source_d ω μ L X F)
    (image : Rd_entry_d γ Γ j) (reg : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP Z)) Ω) (γΩ : M.mem γ Ω)
    (smallPools : ∀ b, M.mem b γ → ∃ χ G, M.mem χ Ω ∧ M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP Z)) ω χ ∧
      M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) L χ ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) G χ ∧
      ∀ n D f, M.mem n ω → Ep_space_d μ n D → M.mem f X →
        Fn0_d D b f → M.mem f G) : M.mem Γ Ω := by
  obtain ⟨s, seq⟩ := wCofinality.hasCofinalSequence
  have cofinal := (js_collapsing_iteration_ambient_cofinality_l Z source.omega wTrans source.transitive
    wCode sourceCode iteration wImage wCofinality seq continuous).1
  have closedBelow (low : M.mem ν σ) : Ec_closed_d ν N ∧ M.mem ν κ := by
    obtain ⟨closed, contains⟩ := hullInputs low
    exact js_relative_reflected_hull_closure_l Z source.omega nTrans vTrans emb crit hull
      wCofinality.isCardinal.1 contains closed
  exact js_relative_ultrapower_cardinal_bound_l Z source sourceCode targetCode actual
    nTrans vTrans emb crit πμ supports slotV derived algebra rud oσ μσ closedBelow agree cofinal
    family image reg γΩ smallPools

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
