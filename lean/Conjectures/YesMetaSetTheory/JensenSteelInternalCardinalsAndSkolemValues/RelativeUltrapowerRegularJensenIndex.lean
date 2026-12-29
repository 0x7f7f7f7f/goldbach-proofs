import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHeight
import YesMetaZFC.SetTheory.Card.Cofinality.OmegaAddition
import YesMetaZFC.SetTheory.Card.Properties.Basic

/-! # 正则环境高度下的 Jensen 宏索引极限性

真实 Jensen 层的序数高度为 `Ω = ω·a`。若 `a` 是零或后继，则高度分别为
空集或 `ω·b+ω`；前者与 `ω < Ω` 冲突，后者与正则基数 `Ω` 对可数序列的
有界性冲突。因此宏索引本身必须是极限序数。
-/

namespace YesMetaZFC.SetTheory.InnerModel

open Definitional.Project

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 正则不可数环境高度排除真实 Jensen 宏索引的零步和后继步。 -/
theoremₛ ja_macro_index_isLimitOrdinal_of_regular_height_l
    {ω Ω A a X : M.Domain}
    (hw : M.IsOmega ω) (hωΩ : M.mem ω Ω)
    (reg : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP Z)) Ω)
    (oa : M.IsOrdinal a) (level : Ja_value_d A a X)
    (height : Ra_height_d Ω X) :
    M.IsLimitOrdinal a := by
  have ow := hw.isOrdinal (ZF.modelsKP Z)
  obtain_dep ⟨μ, mul, _⟩ := ZF.ordinalMultiplication_existsUnique Z (kp_pair_l (ZF.modelsKP Z)) ω oa
  have heightμ := ja_height_l Z hw oa mul level
  have eqΩμ : Ω = μ := Z.1.eq_of_same_members Ω μ fun x =>
    ⟨fun xΩ => (heightμ x).mpr ((height x).mp xΩ),
      fun xμ => (height x).mpr ((heightμ x).mp xμ)⟩
  have mulΩ : M.IsOrdinalMultiplication (kp_pair_l (ZF.modelsKP Z)) Ω ω a := eqΩμ.symm ▸ mul
  rcases oa.classify (ZF.modelsKP Z).1 with empty | ⟨_, ob, succ⟩ | lim
  · exact (((ZF.ordinalMultiplication_zero_iff Z (kp_pair_l (ZF.modelsKP Z)) ow empty).mp mulΩ) ω hωΩ).elim
  · obtain_dep ⟨τ, _, add⟩ :=
      (ZF.ordinalMultiplication_successor_iff Z (kp_pair_l (ZF.modelsKP Z)) ow ob succ).mp mulΩ
    obtain_dep ⟨e, he, heω⟩ := hw.1.1
    have τΩ : M.mem τ Ω :=
      (ZF.ordinalAddition_mem_iff Z (kp_pair_l (ZF.modelsKP Z)) ow add).mpr
        (.inr ⟨e, heω, (ZF.ordinalAddition_zero_iff Z (kp_pair_l (ZF.modelsKP Z)) he).mpr rfl⟩)
    obtain_dep ⟨ℓ, sum, _, _, ℓΩ, _⟩ :=
      ZF.oa_omega_bound_l Z (kp_pair_l (ZF.modelsKP Z)) hw reg.isLimitOrdinal reg hωΩ τΩ
    obtain_dep ⟨_, _, uniqueAdd⟩ := ZF.ordinalAddition_existsUnique Z (kp_pair_l (ZF.modelsKP Z)) τ ow
    have eqℓΩ : ℓ = Ω := (uniqueAdd ℓ sum).trans (uniqueAdd Ω add).symm
    exact (KP.mem_irrefl_d (ZF.modelsKP Z) Ω (eqℓΩ ▸ ℓΩ)).elim
  · exact lim

end YesMetaZFC.SetTheory.InnerModel
