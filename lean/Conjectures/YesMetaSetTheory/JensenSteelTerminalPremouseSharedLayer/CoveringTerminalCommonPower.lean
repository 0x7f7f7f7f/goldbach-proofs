import Conjectures.YesMetaSetTheory.JensenSteelPhalanxFragmentIndexDomainAtSuccessor.PhalanxInternalSuccessorNumbering
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxFirstOverflowMeasure.PhalanxMeasureEndpoint
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateOrdinalCompression

/-! # 末端共同 Jensen 层中的幂集与平方编号 -/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 把 `W` 和求值载体 `Y` 的 `κ` 子集下降到共同 Jensen 层 `B`。
    若 `Y` 恰好就是共同层，可直接读出。若 `Y` 更高，则由共同层的实际
    高度和 `Y` 的可接受性下降。`W` 中的大小界取自其原内部后继基数。
    同一层给出 `W`、`Y` 所使用的同一个实际平方编号。 -/
theoremₛ js_cover_terminal_common_power_l
    {ω κ K W R S Y E F G μ ν η τ B lam : M.Domain}
    (root : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K W R) (limκ : M.IsLimitOrdinal κ)
    (next : Js_internal_cardinal_successor_d Z W κ lam)
    (oμ : M.IsOrdinal μ) (levelW : Ja_value_d E μ W) (accW : Ra_acceptable_d (ZF.modelsKP Z) E μ)
    (levelS : Ja_value_d F ν S)
    (oη : M.IsOrdinal η) (levelY : Ja_value_d G η Y) (accY : Ra_acceptable_d (ZF.modelsKP Z) G η)
    (τW : M.mem τ μ) (τS : M.MemberSubset τ ν) (τY : M.MemberSubset τ η)
    (sharedW : Ja_value_d E τ B) (sharedS : Ja_value_d F τ B) (sharedY : Ja_value_d G τ B)
    (height : Ra_height_d lam B)
    (targetLarge : M.mem τ η → ∀ f, M.mem f Y → ¬ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f lam κ) :
    M.mem κ Y ∧
    (∀ C, M.mem C Y → M.MemberSubset C κ → M.mem C W) ∧
    (∀ C, M.mem C W → M.MemberSubset C κ → M.mem C S) ∧
    ∃ T q, M.mem q W ∧ M.mem q Y ∧ M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z)) T κ κ ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) q T κ := by
  obtain_dep ⟨oLam, κLam, lamW, card, _⟩ := js_phalanx_internal_successor_numbering_l Z root next
  have oτ := oμ.mem τW
  have κB := ((height κ).mp κLam).1
  have lamB : M.MemberSubset lam B := fun x hx => ((height x).mp hx).1
  have belowW := ja_value_mono_l (ZF.models_kpi_l Z) (oμ.transitive τ τW) sharedW levelW
  have belowS := ja_value_mono_l (ZF.models_kpi_l Z) τS sharedS levelS
  have belowY := ja_value_mono_l (ZF.models_kpi_l Z) τY sharedY levelY
  have largeW := js_phalanx_no_small_injection_l Z root oLam lamW card κ κLam
  have descendW C (cW : M.mem C W) (sub : M.MemberSubset C κ) : M.mem C B :=
    ra_acceptable_initial_subset_l Z oμ levelW accW τW sharedW limκ.1 κB lamW lamB largeW cW sub
  have descendY C (cY : M.mem C Y) (sub : M.MemberSubset C κ) : M.mem C B := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oτ oη with rfl | lt | gt
    · exact ja_value_unique_l (ZF.models_kpi_l Z) levelY sharedY ▸ cY
    · let hw := root.omega
      let ow := hw.isOrdinal (ZF.modelsKP Z)
      obtain_dep ⟨a, aMul, _⟩ := ZF.ordinalMultiplication_existsUnique Z (kp_pair_l (ZF.modelsKP Z)) ω oτ
      obtain_dep ⟨b, bMul, _⟩ := ZF.ordinalMultiplication_existsUnique Z (kp_pair_l (ZF.modelsKP Z)) ω oη
      obtain ⟨e, _, eω⟩ := hw.1.1
      have ab := ZF.ordinalMultiplication_isIncreasingOnOrdinals Z (kp_pair_l (ZF.modelsKP Z)) ow ⟨e, eω⟩ τ η oτ oη lt a b aMul bMul
      have aY := ((ja_height_l Z hw oη bMul levelY a).mp ab).1
      have eq := Z.1.eq_of_same_members a lam (fun x => (ja_height_l Z hw oτ aMul sharedY x).trans (height x).symm)
      exact ra_acceptable_initial_subset_l Z oη levelY accY lt sharedY limκ.1 κB (eq ▸ aY)
        lamB (targetLarge lt) cY sub
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) η (τY η gt)).elim
  obtain_dep ⟨T, q, _, qB, square, number⟩ := ja_square_into_l Z root.omega oτ sharedW limκ κB
  exact ⟨belowY κ κB,
    fun C cY sub => belowW C (descendY C cY sub),
    fun C cW sub => belowS C (descendW C cW sub),
    T, q, belowW q qB, belowY q qB, square, number⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
