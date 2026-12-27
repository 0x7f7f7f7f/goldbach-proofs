import YesMetaZFC.Model.SetTheory.Embedding.RankFixed
import YesMetaZFC.SetTheory.Card.Cofinality.Existence
import YesMetaZFC.SetTheory.Card.Cofinality.Comparison

/-! # 坍塌 weasel 的背景共尾度搬运

Jensen–Steel 5.12 使用的 4.23 子步骤。对在原最大基数处连续的迭代图，
将背景中的原共尾序列与迭代图的真实限制复合，得到同长度的新共尾序列。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 给定原迭代图在 `γ` 处连续，从任意已有的 `ν` 共尾图 `s` 构造
    同一迭代的复合图。它的目标共尾度在背景模型中仍是 `ν`。 -/
theoremₛ js_collapsing_iteration_ambient_cofinality_l
    {ω c d W P R S i γ γ' ν s : M.Domain}
    (hw : M.IsOmega ω) (tW : M.TransitiveSet W) (tP : M.TransitiveSet P)
    (mW : Smem_d (kp_pair_l (ZF.modelsKP Z)) c W R) (mP : Smem_d (kp_pair_l (ZF.modelsKP Z)) d P S) (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d W P i)
    (image : Rd_entry_d γ γ' i) (cf : M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) ν γ)
    (seq : M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) s ν γ)
    (cont : ∀ y, M.mem y γ' → ∃ x z, M.mem x γ ∧ Rd_entry_d x z i ∧ M.mem y z) :
    M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) ν γ' ∧ ∃ t, M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) t ν γ' ∧
      ∀ ξ y, Rd_entry_d ξ y t ↔ ∃ x, Rd_entry_d ξ x s ∧ Rd_entry_d x y i := by
  have limitγ := seq.isLimitOrdinal
  have limitγ' := (map.limit_l Z hw tW tP mW mP image).mp limitγ
  have γW := map.1.1.input_mem_of_pairMember image
  obtain ⟨q, cut⟩ := ZF.exists_restriction Z (kp_pair_l (ZF.modelsKP Z)) i γ
  have qP := cut.isSetFunctionFromTo map.1.1 (tW γ γW)
  have mor {x y : M.Domain} (h : Rd_entry_d x y i) : M.mem x γ ↔ M.mem y γ' :=
    (Smap_d.member_l (kp_pair_l (ZF.modelsKP Z)) Z hw mW mP map h image)
  have qfn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) q γ γ' :=
    ⟨qP.1, qP.2.1, fun x hx => by
      obtain ⟨y, _, xy⟩ := qP.2.2 x hx
      exact ⟨y, (mor ((cut.2 x y).mp xy).2).mp hx, xy⟩⟩
  have ordinalValues : M.IsOrdinalValuedSequence (kp_pair_l (ZF.modelsKP Z)) q γ :=
    ⟨⟨limitγ.1, qfn.1, qfn.2.1⟩, fun _ _ _ xy =>
      limitγ'.1.mem (qfn.output_mem_of_pairMember xy)⟩
  have increasing : M.IsIncreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) q γ :=
    ⟨ordinalValues, fun x _ y _ xy a b xa yb =>
      (Smap_d.member_l (kp_pair_l (ZF.modelsKP Z)) Z hw mW mP map ((cut.2 x a).mp xa).2 ((cut.2 y b).mp yb).2).mp xy⟩
  obtainₛ U, range := ⟪ranₛ(q)⟫ using (kp_pair_l (ZF.modelsKP Z)) via qfn
  have union : M.IsUnionOf γ' U := by
    intro y
    constructor
    · intro hy
      obtain ⟨x, z, hx, xz, yz⟩ := cont y hy
      exact ⟨z, (range z).mpr ⟨x, (cut.2 x z).mpr ⟨hx, xz⟩⟩, yz⟩
    · rintro ⟨z, hz, yz⟩
      obtain ⟨x, xz⟩ := (range z).mp hz
      exact limitγ'.1.transitive z (qfn.output_mem_of_pairMember xz) y yz
  have qCof : M.IsCofinalOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) q γ γ' :=
    ⟨limitγ', increasing, ⟨limitγ'.1, ordinalValues, U, range, union⟩,
      fun _ _ _ xy => qfn.output_mem_of_pairMember xy⟩
  have nond : M.IsCofinalNondecreasingOrdinalSequence (kp_pair_l (ZF.modelsKP Z)) q γ γ' :=
    ⟨limitγ', ⟨ordinalValues, fun x hx y hy xy a b xa yb =>
      Or.inr (increasing.2 x hx y hy xy a b xa yb)⟩, qCof.isLimit,
      fun x hx y xy => qCof.value_mem hx xy⟩
  obtain ⟨ν', targetCf⟩ := ZF.cofinality_exists_l (kp_pair_l (ZF.modelsKP Z)) Z limitγ'
  have same := nond.cofinality_eq_lengthCofinality Z (kp_pair_l (ZF.modelsKP Z)) cf targetCf
  obtainₛ t, tf, pairs := ⟪q ∘ s⟫ using (kp_pair_l (ZF.modelsKP Z)) via seq.isSetFunctionFromTo, qfn
  refine ⟨same.symm ▸ targetCf, t, qCof.isCofinal_composition_l Z (kp_pair_l (ZF.modelsKP Z)) seq tf pairs, ?_⟩
  intro ξ y
  constructor
  · intro h
    obtain ⟨_, x, ξx, xy⟩ := (pairs ξ y).mp h
    exact ⟨x, ξx, ((cut.2 x y).mp xy).2⟩
  · rintro ⟨x, ξx, xy⟩
    have ξν := seq.isSetFunctionFromTo.input_mem_of_pairMember ξx
    exact (pairs ξ y).mpr ⟨ξν, x, ξx, (cut.2 x y).mpr ⟨seq.value_mem ξν ξx, xy⟩⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
