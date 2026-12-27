import Conjectures.YesMetaSetTheory.JensenSteelPhalanxReturnOriginalMeasureFragment.PhalanxMeasureIndexDomain
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxReturnOriginalMeasureFragment.PhalanxMeasureSequenceReturn

/-! # 从原索引满射读回测度片段

先由原共同层构造 2.5(3) 满射所用的相对幂集、有限子集集和积。
逐点识别原满射的定义域，再把所构造的同一编号送回原序列条目的总性证明。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 对给定的原满射和原序列条目构造实际定义域编号，继而把原条目
    和总性送到早节点。相对幂集和有限支撑集均按实际成员识别。 -/
theoremₛ js_phalanx_measure_fragment_return_l
    {ω κ δ ρ τ C A α K X R P μ J Y S U ν row ℓ F W T D g : M.Domain}
    (earlySource : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (lateSource : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ J Y S)
    (oα : M.IsOrdinal α) (early : Ja_value_d A α X) (earlyAcc : Ra_acceptable_d (ZF.modelsKP Z) A α)
    (oμ : M.IsOrdinal μ) (late : Ja_value_d P μ Y) (lateAcc : Ra_acceptable_d (ZF.modelsKP Z) P μ)
    (τα : M.MemberSubset τ α) (τμ : M.mem τ μ)
    (earlyShared : Ja_value_d A τ C) (lateShared : Ja_value_d P τ C)
    (trace : ∀ x, M.mem x C → (M.mem x P ↔ M.mem x A))
    (oρ : M.IsOrdinal ρ) (height : Ra_height_d ρ C) (ρY : M.mem ρ Y)
    (lim : M.IsLimitOrdinal δ) (bound : δ = ρ ∨ M.mem δ ρ)
    (equalCase : δ = ρ → Ra_height_d ρ X ∨
      ∃ ζ f, M.mem ζ ρ ∧ M.mem f X ∧ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) f ζ ρ)
    (ρCard : ∀ ζ f, M.mem ζ ρ → M.mem f Y → ¬ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) f ζ ρ)
    (next : Js_internal_cardinal_successor_d Z X κ δ)
    (measure : Js_phalanx_normal_measure_d Y κ U)
    (oν : M.IsOrdinal ν) (νY : M.mem ν Y) (gY : M.mem g Y)
    (powers : Source_d Y κ W) (finite : ∀ a, M.mem a T ↔ M.MemberSubset a δ ∧ Finite_d (kp_pair_l (ZF.modelsKP Z)) ω a)
    (product : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) D W T)
    (fn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) g D ν) (onto : M.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP Z)) g D ν)
    (rowP : M.mem row P) (tag : Rd_triple_d row ν κ F) (fC : M.mem F C)
    (family : Em_source_d ω κ ℓ Y F) :
    M.mem ν ρ ∧ M.mem row C ∧ M.mem row A ∧ Em_source_d ω κ ℓ X F ∧
      Js_internal_cardinal_successor_d Z Y κ δ ∧ Js_phalanx_normal_measure_d X κ U := by
  have comp : Js_phalanx_measure_comparison_d Z ω κ δ ρ X R Y S :=
    ⟨K, J, A, α, P, μ, τ, C, earlySource, lateSource, oα, early, earlyAcc, oμ, late, lateAcc,
      τα, τμ, earlyShared, lateShared, trace, oρ, height, ρY, lim, bound, equalCase, ρCard⟩
  obtain ⟨δρ, lateNext, _, _⟩ := js_phalanx_measure_comparison_cardinal_l Z comp next measure
  obtain_dep ⟨_, _, W', T', D', e, _, _, _, powers', finite', _, _, dY, product', eY, index⟩ :=
    js_phalanx_fragment_index_domain_l Z lateSource oμ late lateAcc τμ lateShared height ρY lim δρ lateNext
  have eqW := Z.1.eq_of_same_members W' W (fun V => (powers' V).trans (powers V).symm)
  have eqT := Z.1.eq_of_same_members T' T (fun a => (finite' a).trans (finite a).symm)
  subst W' T'
  have eqD := Z.1.eq_of_same_members D' D (fun p => (product' p).trans (product p).symm)
  subst D'
  exact js_phalanx_measure_sequence_return_l Z earlySource lateSource oα early earlyAcc oμ late lateAcc
    τα τμ earlyShared lateShared trace oρ height ρY lim bound equalCase ρCard next measure oν νY dY gY eY
    fn onto index rowP tag fC family

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
