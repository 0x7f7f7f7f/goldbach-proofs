import Conjectures.YesMetaSetTheory.JensenSteelBadTreeQueryCoordinateGraph.CoverMiniUniverseCardinalUnbounded
import Conjectures.YesMetaSetTheory.JensenSteelBadTreeQueryCoordinateGraph.CoverRestrictedCollapsingWeaselHeight

/-! # Claim 5.12 的源内最大基数编号

最小内部基数代表给出每个源内序数的真实源内双射。其逆图仍由源的有界分离
恢复，再把逆图的值域沿内部基数的序数包含送入最大内部基数，从而得到原
受限坍塌超幂高度定理所需的精确 `Sc_index_d` 前提。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 最大内部基数为源内每个序数提供同源的实际编号图。 -/
theoremₛ js_greatest_internal_cardinal_indices_l
    {ω κ K X R γ : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R)
    (cardγ : Js_internal_cardinal_d Z source γ)
    (greatest : ∀ ρ, Js_internal_cardinal_d Z source ρ → ρ = γ ∨ M.mem ρ γ) :
    ∀ a, M.mem a X → M.IsOrdinal a →
      ∃ f, M.mem f X ∧ Sc_index_d γ a f := by
  let nonempty : Nonempty {x // M.mem x X} := ⟨⟨ω, source.omega_mem⟩⟩
  have oγ : M.IsOrdinal γ :=
    (rt_ordinal_iff_l source.transitive nonempty (ZF.modelsKP Z) ⟨γ, cardγ.mem⟩).mp
      cardγ.cardinal.1
  intro a ha oa
  obtain ⟨representative, representativeData⟩ :=
    js_internal_cardinal_representative_exists_l Z source ha oa
  have representativeMem := representativeData.cardinal.mem
  have representativeSubset : M.MemberSubset representative γ := by
    rcases greatest representative representativeData.cardinal with same | below
    · intro y hy
      simpa [same] using hy
    · exact fun y hy => oγ.transitive representative below y hy
  obtain ⟨representativeMap, representativeMapMem, representativeBij⟩ :=
    representativeData.bijection
  obtainₛ inverseMap, inverseBij, inverseRows := ⟪invₛ(representativeMap)⟫ via representativeBij
  obtain_dep ⟨_, model⟩ := source.code
  have inverseFn := fn0_of_function_l (ZF.modelsKP Z) inverseBij.1.1
  have inverseMem : M.mem inverseMap X :=
    sc_inverse_mem_l Z source.omega source.transitive model source.theory
      representativeMem ha representativeMapMem inverseFn inverseRows
  have inverseToGamma : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) inverseMap a γ :=
    ⟨inverseBij.1.1.mono_target_l (kp_pair_l (ZF.modelsKP Z)) representativeSubset, inverseBij.1.2⟩
  exact ⟨inverseMap, inverseMem, Sc_index_d.of_injection_l (ZF.modelsKP Z) oγ inverseToGamma⟩

/-- 直接以真实源的最大内部基数替代编号前提，并送入同一个受限超幂高度定理。 -/
theoremₛ js_cover_restricted_collapsing_weasel_height_of_greatest_internal_cardinal_l
    {ω μ μ' K X R N V A B π H κ κ' L θ slots cutSlots F G ν γ Γ c d Y S j σ
      W Rw cw i γw Ω : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R) (sourceCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (wTrans : M.TransitiveSet W) (wCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) cw W Rw)
    (iteration : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω cw c W X i) (wImage : Rd_entry_d γw γ i)
    (wCofinality : M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) ν γw)
    (continuous : ∀ b, M.mem b γ → ∃ a z, M.mem a γw ∧
      Rd_entry_d a z i ∧ M.mem b z)
    (nTrans : M.TransitiveSet N) (vTrans : M.TransitiveSet V)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω N A V B π) (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) N π κ κ')
    (hull : M.IsRangeOf (kp_pair_l (ZF.modelsKP Z)) H π)
    (hullInputs : M.mem ν σ → Ec_closed_d ν H ∧
      ∀ a, (a = ν ∨ M.mem a ν) → M.mem a H)
    (πμ : Rd_entry_d μ μ' π) (supports : M.MemberSubset L μ')
    (slotV : M.MemberSubset slots V) (derived : Es_family_d (kp_pair_l (ZF.modelsKP Z)) π μ L slots F)
    (rud : Rd_closed_d N) (oσ : M.IsOrdinal σ) (μσ : M.mem μ σ)
    (agree : Ea_subset_d ω μ X N) (original : Em_source_d ω μ L X F)
    (restricted : Em_source_d ω μ θ X G) (below : M.MemberSubset θ L)
    (rows : ∀ a U, Rd_entry_d a U G ↔ M.mem a cutSlots ∧ ∃ U₀, Rd_entry_d a U₀ F ∧
      ∀ T, M.mem T U ↔ M.mem T X ∧ M.mem T U₀)
    (targetCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (actual : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω μ θ G c d j)
    (image : Rd_entry_d γ Γ j) (reg : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP Z)) Ω) (γΩ : M.mem γ Ω)
    (cardγ : Js_internal_cardinal_d Z source γ)
    (greatest : ∀ ρ, Js_internal_cardinal_d Z source ρ → ρ = γ ∨ M.mem ρ γ)
    (smallPools : ∀ b, M.mem b γ → ∃ χ G, M.mem χ Ω ∧
      M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP Z)) ω χ ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) L χ ∧
      M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) G χ ∧
      ∀ n D f, M.mem n ω → Ep_space_d μ n D → M.mem f X →
        Fn0_d D b f → M.mem f G) :
    M.mem Γ Ω ∧ ¬ M.mem Ω Y ∧ ∃ height, M.IsOrdinal height ∧ M.MemberSubset height Ω ∧
      ∀ a, M.mem a height ↔ M.mem a Y ∧ M.IsOrdinal a := by
  have indices := js_greatest_internal_cardinal_indices_l Z source cardγ greatest
  exact js_cover_restricted_collapsing_weasel_height_l Z source sourceCode
    wTrans wCode iteration wImage wCofinality continuous nTrans vTrans emb crit hull
    hullInputs πμ supports slotV derived rud oσ μσ agree original restricted below rows
    targetCode actual image reg γΩ indices smallPools

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
