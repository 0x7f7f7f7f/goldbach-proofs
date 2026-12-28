import Conjectures.YesMetaSetTheory.JensenSteelPositiveRootPredicateWitnessCollection.CoverCountablePositiveRootPredicateWitnesses
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateMasterBounds

/-! # 正度归约的目标层有界主码切片

从原第一归约的主码读取一个投影内的 Σ₁ 子集。先用实际有限序列、
有序对和乘积运算在闭包层内构造截面界，再取主码截口得到精确纤维；
最后把同一个界交给正度谓词切片读取。 -/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 原第一归约的投影内 Σ₁ 子集在目标闭包层有实际主码截面，且同一截面界
    在恢复出的原层子集上给出正度谓词切片。 -/
theoremₛ Ra_r1_d.cover_positive_master_slice_l
    {ω A α c C R ρ p β Y Q d S ξ D A' C' : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α)
    (level : Ja_value_d A α C) (sourceModel : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C A R)
    (stage : Ra_r1_d (ZF.modelsKP Z) ω A α c C ρ p β Y Q d S)
    (masterClosed : Ra_closed_d Q Y)
    (projectum : Ra_pr1_d (ZF.modelsKP Z) ω c C ρ)
    (pC : M.mem p C) (generated : Ra_r1_gen_d (ZF.modelsKP Z) ω c C ρ p)
    (targetClosed : Ra_closed_d A' Y)
    (targetInitial : M.MemberSubset Y C')
    (lt : M.mem ξ ρ)
    (hD : Ra_s1_subset_d (kp_pair_l (ZF.modelsKP Z)) ω c C ξ D) :
    ∃ W t T E Vslice,
      M.mem W Y ∧ M.mem W C' ∧ M.mem t Y ∧ M.mem T Y ∧
      Rd_fun_d .pair t t t T ∧ Rd_fun_d .prod ξ T ξ W ∧
      M.mem E Y ∧ M.mem E C' ∧ M.mem D Y ∧ M.mem D C' ∧
      Ra_cut_d Q W E ∧ Rd_fun_d .fiber E t E D ∧
      M.mem Vslice Y ∧ M.mem Vslice C' ∧
      M.MemberSubset Vslice D ∧
      (∀ y, M.mem y Vslice ↔ M.mem y D ∧ M.mem y A') := by
  have lowY : M.MemberSubset ρ Y := fun x hx => ((stage.height x).mp hx).1
  have lowC : M.MemberSubset ρ C := fun x hx => stage.initial x (lowY x hx)
  have limρ : M.IsLimitOrdinal ρ :=
    ja_pr1_limit_l Z hw oa level lowC projectum
  obtain_dep ⟨W, t, T, wY, tY, single, box, readFiber⟩ :=
    Ra_mc_d.bounded_trace_l Z hw oa level sourceModel limρ lowC pC generated
      stage.code masterClosed.1 lowY lt hD
  have tT := masterClosed.1 .pair t t t tY tY tY T single
  obtain_dep ⟨E, cut⟩ := ra_cut_exists_l (ZF.modelsKP Z) Q W
  have eY : M.mem E Y := masterClosed.2 W wY E cut
  have codedFiber : Rd_fiber_d E t D := readFiber E cut
  obtain_dep ⟨F, fY, hF⟩ := masterClosed.1.exists_l (ZF.modelsKP Z) .fiber eY tY eY
  have eq := Z.1.eq_of_same_members F D (fun x => (hF x).trans (codedFiber x).symm)
  subst F
  obtain_dep ⟨Vslice, hVsliceC', hVsliceW, slice⟩ :=
    positive_root_predicate_slice_l Z targetClosed targetInitial fY
  have hcut : Ra_cut_d A' D Vslice := ra_cut_iff_l.mpr slice
  have hVsliceY : M.mem Vslice Y := targetClosed.2 D fY Vslice hcut
  exact ⟨W, t, T, E, Vslice, wY, targetInitial W wY, tY, tT,
    single, box, eY, targetInitial E eY, fY, targetInitial D fY, cut, hF,
    hVsliceY, hVsliceC', hVsliceW, slice⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
