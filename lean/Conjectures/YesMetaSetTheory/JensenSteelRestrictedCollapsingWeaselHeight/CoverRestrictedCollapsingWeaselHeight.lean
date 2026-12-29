import Conjectures.YesMetaSetTheory.JensenSteelRestrictedCollapsingWeaselHeight.CoveringCollapsingWeaselDerivedContinuity
import Conjectures.YesMetaSetTheory.JensenSteelPrefixAndLocalSourceBounds.RelativeUltrapowerSmallRepresentativeBounds
import Conjectures.YesMetaSetTheory.JensenSteelCollapsingUltrapowerHeight.UltrapowerOrdinalBound
import Conjectures.YesMetaSetTheory.JensenSteelPowerCollapsingUltrapowerHeight.PowerRepresentativePool

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

theoremₛ js_restricted_small_representative_pools_l
    {ω μ X L θ γ Ω : M.Domain}
    (below : M.MemberSubset θ L)
    (smallPools : ∀ b, M.mem b γ → ∃ χ G, M.mem χ Ω ∧
      M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP Z)) ω χ ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) L χ ∧
      M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) G χ ∧
      ∀ n D f, M.mem n ω → Ep_space_d μ n D → M.mem f X →
        Fn0_d D b f → M.mem f G) :
    ∀ b, M.mem b γ → ∃ χ G, M.mem χ Ω ∧
      M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP Z)) ω χ ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) θ χ ∧
      M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) G χ ∧
      ∀ n D f, M.mem n ω → Ep_space_d μ n D → M.mem f X →
        Fn0_d D b f → M.mem f G := by
  obtainₛ _, inclusion := ⟪θ ↪ L⟫ using (kp_pair_l (ZF.modelsKP Z)) via below
  intro b hb
  obtain ⟨χ, G, χΩ, infinite, smallSupports, smallFunctions, cover⟩ := smallPools b hb
  obtain ⟨_, supportInjection⟩ := smallSupports
  exact ⟨χ, G, χΩ, infinite,
    ZF.exists_compositionInjection Z (kp_pair_l (ZF.modelsKP Z)) inclusion supportInjection, smallFunctions, cover⟩

private theoremₛ js_restricted_ultrapower_index_transfer_l
    {ω c d X R Y S j γ Γ : M.Domain}
    (hw : M.IsOmega ω) (trX : M.TransitiveSet X) (trY : M.TransitiveSet Y)
    (codeX : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (codeY : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y j) (image : Rd_entry_d γ Γ j)
    (indices : ∀ a, M.mem a X → M.IsOrdinal a → ∃ f, M.mem f X ∧ Sc_index_d γ a f) :
    ∀ a, M.mem a Y → M.IsOrdinal a → ∃ f, M.mem f Y ∧ Sc_index_d Γ a f := by
  let φ : Formula 1 1 := .forallE (.imp (KP.ord0_m .newest)
    (.existsE (sc_index_m (.bound 2) (.bound 1) .newest)))
  have read {U : M.Domain} (tr : M.TransitiveSet U)
      (ne : Nonempty {x // M.mem x U}) (g : (rt_model_l U ne).Domain) :
      Formula.satisfies (⟨fun _ => g, fun _ => g⟩ : Env (rt_model_l U ne) 1) φ ↔
        ∀ a, M.mem a U → M.IsOrdinal a → ∃ f, M.mem f U ∧ Sc_index_d g.val a f := by
    let ρ : Env (rt_model_l U ne) 1 := ⟨fun _ => g, fun _ => g⟩
    have ord (a : (rt_model_l U ne).Domain) :
        Formula.satisfies (ρ.push a) (KP.ord0_m .newest) ↔ M.IsOrdinal a.val :=
      (rt_model_delta_l tr ne (KP.ord0_delta_l _) (ρ.push a)).trans (KP.ord0_sat_l (ZF.modelsKP Z) ..)
    have index (a f : (rt_model_l U ne).Domain) :
        Formula.satisfies ((ρ.push a).push f) (sc_index_m (.bound 2) (.bound 1) .newest) ↔
          Sc_index_d g.val a.val f.val :=
      (rt_model_delta_l tr ne (sc_index_delta_l ..) ((ρ.push a).push f)).trans (sc_index_sat_l (ZF.modelsKP Z) ..)
    change Formula.satisfies ρ φ ↔ _
    simp only [φ, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
      Formula.satisfies_exists_iff, ord, index]
    constructor
    · intro h a ha oa
      obtain ⟨f, hf⟩ := h ⟨a, ha⟩ oa
      exact ⟨f.val, f.property, hf⟩
    · intro h a oa
      obtain ⟨f, hU, hf⟩ := h a.val a.property oa
      exact ⟨⟨f, hU⟩, hf⟩
  let γ₀ : {x // M.mem x X} := ⟨γ, map.1.1.input_mem_of_pairMember image⟩
  let Γ₀ : {y // M.mem y Y} := ⟨Γ, map.1.1.output_mem_of_pairMember image⟩
  let nx : Nonempty {x // M.mem x X} := ⟨γ₀⟩
  let ny : Nonempty {y // M.mem y Y} := ⟨Γ₀⟩
  obtainₛ z, hz := ⟪∅[M]⟫
  have transfer := spred_source_l (kp_pair_l (ZF.modelsKP Z)) Z hw
    ⟨c, R, d, S, codeX.empty_pred_l (kp_pair_l (ZF.modelsKP Z)) hz, codeY.empty_pred_l (kp_pair_l (ZF.modelsKP Z)) hz, map⟩
    nx ny φ (by simp -implicitDefEqProofs [φ, Definitional.Formula.FreeClosed])
    ⟨fun _ => γ₀, fun _ => γ₀⟩ ⟨fun _ => Γ₀, fun _ => Γ₀⟩ (fun _ => image)
  exact (read trY ny Γ₀).mp (transfer.mp ((read trX nx γ₀).mpr indices))

theoremₛ js_cover_restricted_collapsing_weasel_height_l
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
    (indices : ∀ a, M.mem a X → M.IsOrdinal a → ∃ f, M.mem f X ∧ Sc_index_d γ a f)
    (smallPools : ∀ b, M.mem b γ → ∃ χ G, M.mem χ Ω ∧
      M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP Z)) ω χ ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) L χ ∧
      M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) G χ ∧
      ∀ n D f, M.mem n ω → Ep_space_d μ n D → M.mem f X →
        Fn0_d D b f → M.mem f G) :
    M.mem Γ Ω ∧ ¬ M.mem Ω Y ∧ ∃ height, M.IsOrdinal height ∧ M.MemberSubset height Ω ∧
      ∀ a, M.mem a height ↔ M.mem a Y ∧ M.IsOrdinal a := by
  obtain ⟨T, cofinal, actualImage⟩ := js_relative_hull_restricted_ultrapower_continuous_l Z
    source sourceCode wTrans wCode iteration wImage wCofinality continuous nTrans vTrans emb
    crit hull hullInputs πμ supports slotV derived rud oσ μσ agree original restricted below
    rows actual image
  have oΩ := reg.isCardinal.1
  have oγ := oΩ.mem γΩ
  have transY := actual.transitive_l Z targetCode.1
  have map := actual.elementary_l Z sourceCode.1 targetCode.1
  have γX := map.1.1.input_mem_of_pairMember image
  obtain ⟨g, cut⟩ := ZF.exists_restriction Z (kp_pair_l (ZF.modelsKP Z)) j γ
  have fnY := cut.isSetFunctionFromTo map.1.1 (source.transitive γ γX)
  have fn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) g γ Ω := by
    refine ⟨fnY.1, fnY.2.1, fun b hb => ?_⟩
    obtain ⟨y, _, by'⟩ := fnY.2.2 b hb
    have imageB := ((cut.2 b y).mp by').2
    obtain ⟨χ, pool, χΩ, infinite, smallSupports, smallFunctions, cover⟩ :=
      js_restricted_small_representative_pools_l Z below smallPools b hb
    exact ⟨y, js_ultrapower_ordinal_bound_l Z source sourceCode targetCode actual
      restricted (oγ.mem hb) imageB reg.isCardinal χΩ infinite smallSupports
      smallFunctions cover, by'⟩
  obtainₛ U, range := ⟪ranₛ(g)⟫ using (kp_pair_l (ZF.modelsKP Z)) via fn
  obtain ⟨B, BΩ, upper⟩ := (reg.range_bounded_of_domain_mem Z (kp_pair_l (ZF.modelsKP Z)) γΩ fn range).exists_bound
  have ΓB : M.MemberSubset Γ B := by
    intro x hx
    obtain ⟨y, hyT, xy⟩ := (cofinal.2.2 x).mp hx
    obtain ⟨a, aγ, ay⟩ := (actualImage y).mp hyT
    have yU := (range y).mpr ⟨a, (cut.2 a y).mpr ⟨aγ, ay⟩⟩
    exact (upper y yU).elim (fun eq => eq ▸ xy)
      (fun yb => (oΩ.mem BΩ).transitive y yb x xy)
  have ΓΩ := ordinal_down_l (ZF.modelsKP Z) cofinal.1.1 oΩ ΓB BΩ
  have targetIndices := js_restricted_ultrapower_index_transfer_l Z source.omega source.transitive
    transY sourceCode targetCode map image indices
  have noΩ (h : M.mem Ω Y) : False := by
    obtain ⟨f, _, idx⟩ := targetIndices Ω h oΩ
    exact ZF.cardinal_not_le_member_l (kp_pair_l (ZF.modelsKP Z)) Z reg.isCardinal ΓΩ (idx.bound_l (ZF.modelsKP Z))
  obtain ⟨height, ht, read⟩ := KP.ordinal_part_l (ZF.modelsKP Z) transY
  refine ⟨ΓΩ, noΩ, height, ht, ?_, read⟩
  intro a ha
  obtain ⟨aY, oa⟩ := (read a).mp ha
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oa oΩ with eq | lt | gt
  · exact (noΩ (eq ▸ aY)).elim
  · exact lt
  · exact (noΩ (transY a aY Ω gt)).elim

theoremₛ js_power_bound_restricted_representative_pools_l
    {ω μ K X R μ' L θ γ Ω τ : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R) (reg : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP Z)) Ω)
    (ωΩ : M.mem ω Ω) (μ'Ω : M.mem μ' Ω)
    (supports : M.MemberSubset L μ') (below : M.MemberSubset θ L)
    (oτ : M.IsOrdinal τ) (ωτ : M.mem ω τ) (μτ : M.mem μ τ) (γτ : M.mem γ τ)
    (powerClosed : ∀ θ, M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP Z)) ω θ → M.mem θ τ →
      ∀ P, M.IsPowerSetOf P θ →
        ∃ ξ, M.mem ξ Ω ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) P ξ) :
    ∀ b, M.mem b γ → ∃ χ G, M.mem χ Ω ∧
      M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP Z)) ω χ ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) θ χ ∧
      M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) G χ ∧
      ∀ n D f, M.mem n ω → Ep_space_d μ n D → M.mem f X →
        Fn0_d D b f → M.mem f G := by
  have pools := js_power_bound_representative_pool_l Z source reg ωΩ μ'Ω supports
    oτ ωτ μτ γτ powerClosed
  exact js_restricted_small_representative_pools_l Z below pools

theoremₛ js_power_restricted_representative_pools_l
    {ω μ K X R μ' L θ γ Ω θ₀ P χ : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K X R) (reg : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP Z)) Ω)
    (har : M.IsHartogsNumber (kp_pair_l (ZF.modelsKP Z)) Ω χ) (inf : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP Z)) ω θ₀)
    (pow : M.IsPowerSetOf P θ₀) (card : M.IsCardinalOf (kp_pair_l (ZF.modelsKP Z)) χ P)
    (small : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) μ θ₀)
    (μ'Ω : M.mem μ' Ω) (supports : M.MemberSubset L μ')
    (γΩ : M.mem γ Ω) (below : M.MemberSubset θ L) :
    ∀ b, M.mem b γ → ∃ χ G, M.mem χ Ω ∧
      M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP Z)) ω χ ∧ M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) θ χ ∧
      M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP Z)) G χ ∧
      ∀ n D f, M.mem n ω → Ep_space_d μ n D → M.mem f X →
        Fn0_d D b f → M.mem f G := by
  have pools := js_power_representative_pool_l Z source reg.isLimitOrdinal har inf pow card
    small μ'Ω supports γΩ
  refine js_restricted_small_representative_pools_l Z below ?_
  intro b hb
  obtain ⟨G, pool⟩ := pools b hb
  exact ⟨χ, G, pool⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
