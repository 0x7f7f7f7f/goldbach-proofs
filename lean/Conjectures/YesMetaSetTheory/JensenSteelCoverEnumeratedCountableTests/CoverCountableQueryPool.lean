import YesMetaZFC.SetTheory.Card.CountablePair
import Conjectures.YesMetaSetTheory.JensenSteelCoverCommonCountableTests.CoverCountableTestRecords

/-! # 可数两根坍塌中的普通测度查询

一个查询由左根的支撑名字和测度族名字以及两根公共部分的子集名字组成。
使用实际笛卡尔积编码全部三元组，允许相同的名字出现在多个位置。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 右嵌套的实际三元组，分别指向支撑、测度族和待判定的子集。 -/
set_predicate Js_countable_query_d / js_countable_query_m (q x₀ x₁ x₂) in M :=
  ⟪∃ r, kpair0_sat_l(q, x₀, r) ∧ kpair0_sat_l(r, x₁, x₂)⟫

include Z in
theoremₛ js_cover_countable_query_pool_l {ω C X₀ H : M.Domain}
    (hw : M.IsOmega ω) (transitive : M.TransitiveSet C) (small : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) C ω)
    (root : M.mem X₀ C) (overlap : M.MemberSubset H C) :
    ∃ Q, M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) Q ω ∧
      (∀ q, M.mem q Q ↔ ∃ x₀ x₁ x₂, M.mem x₀ X₀ ∧ M.mem x₁ X₀ ∧ M.mem x₂ H ∧
        Js_countable_query_d q x₀ x₁ x₂) ∧
      ∀ x₀ x₁ x₂, M.mem x₀ X₀ → M.mem x₁ X₀ → M.mem x₂ H →
        ∃ q, M.mem q Q ∧ Js_countable_query_d q x₀ x₁ x₂ := by
  obtain ⟨J, inj⟩ := small
  have count {X} (sub : M.MemberSubset X C) : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) X ω := by
    obtainₛ K, inc := ⟪X ↪ C⟫ using (kp_pair_l (ZF.modelsKP Z)) via sub
    exact ZF.exists_compositionInjection Z (kp_pair_l (ZF.modelsKP Z)) inc inj
  have count₀ := count (transitive X₀ root)
  have countH := count overlap
  obtainₛ R, pair := ⟪X₀ × H⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtainₛ Q, triples := ⟪X₀ × R⟫ using (kp_pair_l (ZF.modelsKP Z))
  refine ⟨Q, ZF.countable_product_l (kp_pair_l (ZF.modelsKP Z)) Z hw count₀ (ZF.countable_product_l (kp_pair_l (ZF.modelsKP Z)) Z hw count₀ countH pair) triples,
    ?_, ?_⟩
  · intro q
    constructor
    · intro hq
      obtain_dep ⟨x₀, hx₀, r, hr, qr⟩ := (triples q).mp hq
      obtain_dep ⟨x₁, hx₁, x₂, hx₂, rr⟩ := (pair r).mp hr
      exact ⟨x₀, x₁, x₂, hx₀, hx₁, hx₂, r, qr, rr⟩
    · rintro ⟨x₀, x₁, x₂, hx₀, hx₁, hx₂, r, qr, rr⟩
      exact (triples q).mpr ⟨x₀, hx₀, r, (pair r).mpr ⟨x₁, hx₁, x₂, hx₂, rr⟩, qr⟩
  · intro x₀ x₁ x₂ hx₀ hx₁ hx₂
    obtain_dep ⟨r, rr⟩ := (kp_pair_l (ZF.modelsKP Z)).total x₁ x₂
    obtain_dep ⟨q, qr⟩ := (kp_pair_l (ZF.modelsKP Z)).total x₀ r
    exact ⟨q, (triples q).mpr ⟨x₀, hx₀, r, (pair r).mpr ⟨x₁, hx₁, x₂, hx₂, rr⟩, qr⟩, r, qr, rr⟩

theoremₛ Js_countable_query_d.unique_l {q x₀ x₁ x₂ y₀ y₁ y₂ : M.Domain}
    (left : Js_countable_query_d q x₀ x₁ x₂) (right : Js_countable_query_d q y₀ y₁ y₂) :
    x₀ = y₀ ∧ x₁ = y₁ ∧ x₂ = y₂ := by
  obtain_dep ⟨r, qr, rr⟩ := left
  obtain_dep ⟨s, qs, ss⟩ := right
  obtain ⟨eq₀, rfl⟩ := kpair_injective_l M qr qs
  exact ⟨eq₀, kpair_injective_l M rr ss⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
