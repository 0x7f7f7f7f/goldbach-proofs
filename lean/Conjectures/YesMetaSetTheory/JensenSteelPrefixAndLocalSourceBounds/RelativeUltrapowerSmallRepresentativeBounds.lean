import Conjectures.YesMetaSetTheory.JensenSteelReflectedUltrapowerCardinalBound.RelativeUltrapowerFromReflection
import YesMetaZFC.SetTheory.Card.PowerBound

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private set_predicate Js_power_pool_function_d / js_power_pool_function_m (ω μ b f) in M :=
  ⟪∃ n ∈ ω, ∃ D, Ep_space_d(μ, n, D) ∧ Fn0_d(D, b, f)⟫

private theoremₛ js_partial_function_power_bound_l {ω γ A B θ P}
    (hw : M.IsOmega ω) (kinf : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP Z)) ω θ)
    (smallγ : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) γ θ) (pow : M.IsPowerSetOf P θ)
    (small : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) B θ)
    (domain : ∀ f, M.mem f A → ∃ D, M.MemberSubset D B ∧ Fn0_d D γ f) :
    M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) A P := by
  obtainₛ prod, prodRead := ⟪B × γ⟫ using (kp_pair_l (ZF.modelsKP Z))
  obtainₛ codes, codesRead := ⟪𝒫(prod)⟫
  have subset : M.MemberSubset A codes := by
    intro f hf
    obtain_dep ⟨D, dB, fn⟩ := domain f hf
    apply (codesRead f).mpr
    intro p hp
    obtain_dep ⟨x, hx, y, hy, pair⟩ := fn.1 p hp
    exact (prodRead p).mpr ⟨x, dB x hx, y, hy, pair⟩
  obtain_dep ⟨_, inc⟩ := ZF.exists_inclusionInjection Z (kp_pair_l (ZF.modelsKP Z)) subset
  obtain_dep ⟨g, ginj⟩ := ZF.infinite_product_l (kp_pair_l (ZF.modelsKP Z)) Z hw kinf small smallγ prodRead
  obtain_dep ⟨_, lift⟩ := ZF.power_injection_l (kp_pair_l (ZF.modelsKP Z)) Z codesRead pow ginj
  exact ZF.exists_compositionInjection Z (kp_pair_l (ZF.modelsKP Z)) inc lift

theoremₛ js_power_bound_representative_pool_l
    {ω μ K X R μ' L γ Ω τ : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R) (reg : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP Z)) Ω)
    (ωΩ : M.mem ω Ω) (μ'Ω : M.mem μ' Ω)
    (supports : M.MemberSubset L μ')
    (oτ : M.IsOrdinal τ) (ωτ : M.mem ω τ)
    (μτ : M.mem μ τ) (γτ : M.mem γ τ)
    (powerClosed : ∀ θ, M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP Z)) ω θ → M.mem θ τ →
      ∀ P, M.IsPowerSetOf P θ →
        ∃ ξ, M.mem ξ Ω ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) P ξ) :
    ∀ b, M.mem b γ → ∃ χ G, M.mem χ Ω ∧ M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP Z)) ω χ ∧
      M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) L χ ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) G χ ∧
      ∀ n D f, M.mem n ω → Ep_space_d μ n D → M.mem f X →
        Fn0_d D b f → M.mem f G := by
  obtainₛ l, supportInj := ⟪L ↪ μ'⟫ using (kp_pair_l (ZF.modelsKP Z)) via supports
  intro b bγ
  have bτ := oτ.transitive γ γτ b bγ
  obtain_dep ⟨θ, θτ, inf, bθ, ⟨_, μθInj⟩⟩ :=
    ZF.common_cardinal_l (kp_pair_l (ZF.modelsKP Z)) Z oτ ωτ bτ μτ
  obtain_dep ⟨_, _, index⟩ := source.finite_index_l Z (oτ.mem μτ)
  have Kθ := ZF.exists_compositionInjection Z (kp_pair_l (ZF.modelsKP Z)) index μθInj
  have finite := source.finite_l (ZF.modelsKP Z)
  obtainₛ P, pow := ⟪𝒫(θ)⟫
  obtain ⟨ξ, ξΩ, Pξ⟩ := powerClosed θ inf θτ P pow
  obtain ⟨χ, χΩ, chiInf, μ'χ, ξχ⟩ :=
    ZF.common_cardinal_l (kp_pair_l (ZF.modelsKP Z)) Z reg.isCardinal.1 ωΩ μ'Ω ξΩ
  obtain ⟨_, μ'χInj⟩ := μ'χ
  obtain ⟨_, ξχInj⟩ := ξχ
  obtain ⟨_, PξInj⟩ := Pξ
  have Lχ := ZF.exists_compositionInjection Z (kp_pair_l (ZF.modelsKP Z)) supportInj μ'χInj
  have Pχ := ZF.exists_compositionInjection Z (kp_pair_l (ZF.modelsKP Z)) PξInj ξχInj
  obtainₛ G, graph := ⟪f ∈ X | Js_power_pool_function_d(ω, μ, b, f)⟫
  have GP : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) G P := by
    apply js_partial_function_power_bound_l Z source.omega inf bθ pow Kθ
    intro f hf
    obtain ⟨_, n, hn, D, space, fn⟩ := (graph f).mp hf
    refine ⟨D, ?_, fn⟩
    intro s hs
    exact (finite s).mpr ⟨n, hn, fn0_function_l (ZF.modelsKP Z) ((space s).mp hs)⟩
  obtain ⟨_, GPInj⟩ := GP
  obtain ⟨_, PχInj⟩ := Pχ
  exact ⟨χ, G, χΩ, chiInf, Lχ, ZF.exists_compositionInjection Z (kp_pair_l (ZF.modelsKP Z)) GPInj PχInj,
    fun n D f hn space hf fn => (graph f).mpr ⟨hf,n,hn,D,space,fn⟩⟩

theoremₛ js_power_bound_relative_ultrapower_cardinal_bound_l
    {ω μ μ' K X R N V A B π κ κ' L slots F ν γ Γ c d Y S j σ Ω τ : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R) (sourceCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R)
    (targetCode : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (actual : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω μ L F c d j)
    (Ntrans : M.TransitiveSet N) (Vtrans : M.TransitiveSet V)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω N A V B π) (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) N π κ κ')
    (πμ : Rd_entry_d μ μ' π) (supports : M.MemberSubset L μ')
    (slotV : M.MemberSubset slots V) (derived : Es_family_d (kp_pair_l (ZF.modelsKP Z)) π μ L slots F)
    (rud : Rd_closed_d N)
    (oσ : M.IsOrdinal σ) (μσ : M.mem μ σ)
    (closedBelow : M.mem ν σ → Ec_closed_d ν N ∧ M.mem ν κ)
    (agree : Ea_subset_d ω μ X N) (cf : M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) ν γ)
    (family : Em_source_d ω μ L X F) (image : Rd_entry_d γ Γ j)
    (reg : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP Z)) Ω) (γΩ : M.mem γ Ω) (ωΩ : M.mem ω Ω)
    (μ'Ω : M.mem μ' Ω) (oτ : M.IsOrdinal τ) (ωτ : M.mem ω τ)
    (μτ : M.mem μ τ) (γτ : M.mem γ τ)
    (powerClosed : ∀ θ, M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP Z)) ω θ → M.mem θ τ →
      ∀ P, M.IsPowerSetOf P θ →
        ∃ ξ, M.mem ξ Ω ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) P ξ) :
    M.mem Γ Ω := by
  have pools := js_power_bound_representative_pool_l Z source reg ωΩ μ'Ω supports
    oτ ωτ μτ γτ powerClosed
  exact js_relative_ultrapower_cardinal_bound_l Z source sourceCode targetCode actual
    Ntrans Vtrans emb crit πμ supports slotV derived rud oσ μσ closedBelow agree cf
    family image reg γΩ pools

theoremₛ js_power_bound_relative_hull_ultrapower_cardinal_bound_l
    {ω μ μ' K X R N V A B π H κ κ' L slots F ν γ Γ c d Y S j σ Ω τ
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
    (rud : Rd_closed_d N)
    (oσ : M.IsOrdinal σ) (μσ : M.mem μ σ)
    (agree : Ea_subset_d ω μ X N) (family : Em_source_d ω μ L X F)
    (image : Rd_entry_d γ Γ j) (reg : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP Z)) Ω) (γΩ : M.mem γ Ω)
    (ωΩ : M.mem ω Ω) (μ'Ω : M.mem μ' Ω)
    (oτ : M.IsOrdinal τ) (ωτ : M.mem ω τ)
    (μτ : M.mem μ τ) (γτ : M.mem γ τ)
    (powerClosed : ∀ θ, M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP Z)) ω θ → M.mem θ τ →
      ∀ P, M.IsPowerSetOf P θ →
        ∃ ξ, M.mem ξ Ω ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) P ξ) :
    M.mem Γ Ω := by
  have pools := js_power_bound_representative_pool_l Z source reg ωΩ μ'Ω supports
    oτ ωτ μτ γτ powerClosed
  exact js_relative_hull_ultrapower_cardinal_bound_l Z source sourceCode wTrans wCode
    iteration wImage wCofinality continuous targetCode actual nTrans vTrans emb crit hull
    hullInputs πμ supports slotV derived rud oσ μσ agree family image reg γΩ pools

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
