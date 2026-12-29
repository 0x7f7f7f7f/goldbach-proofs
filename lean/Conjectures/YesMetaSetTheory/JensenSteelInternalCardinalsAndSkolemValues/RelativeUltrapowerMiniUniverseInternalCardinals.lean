import Conjectures.YesMetaSetTheory.JensenSteelInternalCardinalsAndSkolemValues.RelativeUltrapowerMiniUniverseHeight
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxFirstOverflowMeasure.PhalanxMeasureEndpoint
import Conjectures.YesMetaSetTheory.JensenSteelInternalCardinalsAndSkolemValues.RelativeUltrapowerRegularJensenIndex

/-! # mini-universe 源的内部基数截点

不把背景 Ω 以下的环境基数无界性带入 mini-universe 分支。这里直接读取真实
Jensen 源的传递隶属模型：源内基数以及两个源内无限极限基数 θ < ρ < Ω。
ρ 的源内基数性经源内 Cantor--Bernstein 排除 ρ 到 θ 的源内单射，从而取得
原超幂所需的 Jensen 截点。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 序数属于真实传递隶属源，且在该源的配对解释下是初始序数。 -/
structure Js_internal_cardinal_d
    {ω κ K X R : M.Domain} (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R) (ρ : M.Domain) : Prop where
  mem : M.mem ρ X
  cardinal : let nonempty : Nonempty {x // M.mem x X} := ⟨⟨ω, source.omega_mem⟩⟩
    (rt_model_l X nonempty).IsCardinal
      (rt_pair_l source.transitive nonempty Z.1 (source.algebra_l (ZF.modelsKP Z)).pair) ⟨ρ, mem⟩

/-- 源内基数 ρ 排除任何源内从 ρ 到较小序数 θ 的单射。 -/
theoremₛ js_internal_cardinal_no_injection_l
    {ω κ K X R θ ρ : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R)
    (oρ : M.IsOrdinal ρ)
    (θρ : M.mem θ ρ)
    (cardρ : Js_internal_cardinal_d Z source ρ)
    {f : M.Domain} (fX : M.mem f X)
    (hf : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f ρ θ) : False := by
  let nonempty : Nonempty {x // M.mem x X} := ⟨⟨ω, source.omega_mem⟩⟩
  let N := rt_model_l X nonempty
  let pairs := (source.algebra_l (ZF.modelsKP Z)).pair
  let J := rt_pair_l source.transitive nonempty Z.1 pairs
  let a : N.Domain := ⟨ρ, cardρ.mem⟩
  have card : N.IsCardinal J a := cardρ.cardinal
  have noBijection : ∀ ζ g, M.mem ζ ρ → M.mem g X →
      ¬ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) g ζ ρ := by
    intro ζ g ζρ gX bij
    have ζX := source.transitive ρ cardρ.mem ζ ζρ
    let z : N.Domain := ⟨ζ, ζX⟩
    let G : N.Domain := ⟨g, gX⟩
    have internal : N.IsSetBijectionFromTo J G z a :=
      (rt_bijection_l source.transitive nonempty Z.1 (KP.exists_pair (ZF.modelsKP Z)) pairs G z a).mpr bij
    exact card.2 z ζρ ⟨G, internal⟩
  exact js_phalanx_no_small_injection_l Z source oρ cardρ.mem noBijection θ θρ f fX hf

/-- 源内两个无限极限基数给出每个有界序数及有限列字母表共同的 Jensen 截点。 -/
theoremₛ js_mini_universe_internal_cardinal_cuts_l
    {ω κ K X R A a Ω : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R)
    (oΩ : M.IsOrdinal Ω)
    (oa : M.IsOrdinal a) (limitIndex : M.IsLimitOrdinal a)
    (level : Ja_value_d A a X) (height : Ra_height_d Ω X)
    (internalCardinals : ∀ ξ, M.mem ξ Ω →
      ∃ θ, M.mem θ Ω ∧ M.mem ξ θ ∧ M.IsLimitOrdinal θ ∧
        Js_internal_cardinal_d Z source θ)
    (KX : M.mem K X) :
    ∀ b, M.mem b X → M.IsOrdinal b →
      ∃ β C θ μ, M.IsLimitOrdinal β ∧ M.mem β a ∧
        Ja_value_d A β C ∧ Ra_height_d μ C ∧
        Ra_cardinal_cut_d (ZF.modelsKP Z) X θ μ ∧ M.mem μ Ω ∧ M.mem K C ∧ M.mem b C := by
  intro b bX ob
  let Kpi := ZF.models_kpi_l Z
  obtain_dep ⟨β0, C0, β0a, level0, KC0, bC0⟩ :=
    js_mini_common_previous_l Z oa limitIndex level KX bX
  have oβ0 := oa.mem β0a
  obtain_dep ⟨ρ0, mul0, _⟩ := ZF.ordinalMultiplication_existsUnique Z (kp_pair_l (ZF.modelsKP Z)) ω oβ0
  have oρ0 := ZF.ordinalMultiplication_isOrdinal Z (kp_pair_l (ZF.modelsKP Z)) (source.omega.isOrdinal (ZF.modelsKP Z)) oβ0 mul0
  have height0 := ja_height_l Z source.omega oβ0 mul0 level0
  obtain_dep ⟨V, vX, cut0⟩ :=
    ja_ordinal_part_l Z oa level (ja_value_mem_l Kpi β0a level0 level)
  have ρ0X : M.mem ρ0 X :=
    (Z.1.eq_of_same_members V ρ0 (fun x => (cut0 x).trans (height0 x).symm)) ▸ vX
  have ρ0Ω := (height ρ0).mpr ⟨ρ0X, oρ0⟩
  obtain_dep ⟨θ, θΩ, ρ0θ, limθ, cardθ⟩ := internalCardinals ρ0 ρ0Ω
  obtain_dep ⟨ρ, ρΩ, θρ, limρ, cardρ⟩ := internalCardinals θ θΩ
  have θX := cardθ.mem
  have ρX := cardρ.mem
  have oρ := oΩ.mem ρΩ
  obtain_dep ⟨β, B, oβ, mul, levelB, heightB⟩ := ja_height_exists_l Z (A := A) source.omega limρ
  have βa : M.mem β a := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oβ oa with eq | lt | gt
    · exfalso
      have sub : M.MemberSubset a β := fun x hx => eq.symm ▸ hx
      have ρB := ja_value_mono_l Kpi sub level levelB ρ ρX
      exact KP.mem_irrefl_d (ZF.modelsKP Z) ρ ((heightB ρ).mpr ⟨ρB, oρ⟩)
    · exact lt
    · exfalso
      have sub : M.MemberSubset a β := fun x hx => oβ.transitive a gt x hx
      have ρB := ja_value_mono_l Kpi sub level levelB ρ ρX
      exact KP.mem_irrefl_d (ZF.modelsKP Z) ρ ((heightB ρ).mpr ⟨ρB, oρ⟩)
  have noρ : ∀ f, M.mem f X → ¬ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) f ρ θ := by
    intro f fX hf
    exact js_internal_cardinal_no_injection_l Z source limρ.1 θρ cardρ fX hf
  obtain_dep ⟨γ, C, μ, limγ, γβ, levelC, _, heightC, cut⟩ :=
    js_mini_least_large_height_l Z source.omega oa level βa mul limθ θX noρ
  have oγ := limγ.1
  have μΩ : M.mem μ Ω := (height μ).mpr ⟨cut.inside, cut.limit.1⟩
  have θC := ((heightC θ).mp cut.baseMem).1
  have notInEarlier : ¬ M.mem θ C0 := by
    intro mem
    exact KP.mem_irrefl_d (ZF.modelsKP Z) θ
      ((oΩ.mem θΩ).transitive ρ0 ρ0θ θ ((height0 θ).mpr ⟨mem, oΩ.mem θΩ⟩))
  have β0γ : M.mem β0 γ := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oβ0 oγ with eq | lt | gt
    · exact (notInEarlier (ja_value_mono_l Kpi (fun x hx => eq.symm ▸ hx) levelC level0 θ θC)).elim
    · exact lt
    · exact (notInEarlier (ja_value_mono_l Kpi (oβ0.transitive γ gt) levelC level0 θ θC)).elim
  have sub : M.MemberSubset β0 γ := oγ.transitive β0 β0γ
  have γa : M.mem γ a := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oγ oβ with eq | lt | gt
    · exact eq.symm ▸ βa
    · exact oa.transitive β βa γ lt
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) β (γβ β gt)).elim
  exact ⟨γ, C, θ, μ, limγ, γa, levelC, heightC, cut, μΩ,
    ja_value_mono_l Kpi sub level0 levelC K KC0,
    ja_value_mono_l Kpi sub level0 levelC b bC0⟩

/-- Claim 5.12 的 mini-universe 条件形式：只使用源内基数，不使用环境基数无界性。 -/
theoremₛ js_mini_universe_internal_cardinals_ultrapower_height_le_l
    {ω μ K X R c L F Y S d j Ω A a : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R) (sourceCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (targetCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (actual : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω μ L F c d j)
    (family : Em_source_d ω μ L X F)
    (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP Z)) Ω) (ωΩ : M.mem ω Ω) (LΩ : M.mem L Ω)
    (oa : M.IsOrdinal a)
    (level : Ja_value_d A a X) (height : Ra_height_d Ω X)
    (acceptable : Ra_acceptable_d (ZF.modelsKP Z) A a)
    (internalCardinals : ∀ ξ, M.mem ξ Ω →
      ∃ θ, M.mem θ Ω ∧ M.mem ξ θ ∧ M.IsLimitOrdinal θ ∧
        Js_internal_cardinal_d Z source θ) :
    ∃ δ, M.IsOrdinal δ ∧ (M.mem δ Ω ∨ δ = Ω) ∧
      ∀ x, M.mem x δ ↔ M.mem x Y ∧ M.IsOrdinal x := by
  have background : M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP Z)) ω Ω := ⟨regular.isCardinal, ωΩ⟩
  have limitIndex := ja_macro_index_isLimitOrdinal_of_regular_height_l Z source.omega ωΩ regular oa level height
  have transY := actual.transitive_l Z targetCode.1
  have cuts := js_mini_universe_internal_cardinal_cuts_l Z source background.1.1
    oa limitIndex level height internalCardinals source.finite.mem_l
  have noΩ := js_phalanx_mini_successor_height_le_l Z source sourceCode targetCode
    family actual background LΩ oa level acceptable cuts
  obtain_dep ⟨δ, oδ, read⟩ := KP.ordinal_part_l (ZF.modelsKP Z) transY
  refine ⟨δ, oδ, ?_, read⟩
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oδ background.1.1 with eq | lt | gt
  · exact Or.inr eq
  · exact Or.inl lt
  · exact (noΩ ((read Ω).mp gt).1).elim

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
