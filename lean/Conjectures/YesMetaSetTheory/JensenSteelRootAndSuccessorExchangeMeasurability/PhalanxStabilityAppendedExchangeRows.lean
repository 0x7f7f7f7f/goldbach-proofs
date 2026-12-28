import Conjectures.YesMetaSetTheory.JensenSteelRootAndSuccessorExchangeMeasurability.PhalanxStabilityReflectedMeasures
import Conjectures.YesMetaSetTheory.JensenSteelCoverReflectedRootStability.PhalanxCoverAppendExchange

/-! # Claim 5.5：追加交换表中的可测反例

根行通过恒等腿运送背景共尾数。后继行通过实际长超幂读出临界点。两边
都对原反例指定的序数运用反塌缩，而后继行的原比较图资料仍需由正规性产生。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 根行和实际长超幂后继行上的候选点都不可测。候选点由调用者固定，必须
    带有该行的内部共尾数与后继基数见证。 -/
theoremₛ js_cover_all_appended_measurable_excluded_ultra_l
    {ω a s t T Q G E L D L' Ebar Wbar κ W R c ν
      N V A B π H critPoint critImage κ' : M.Domain}
    (maps : Js_phalanx_actual_maps_d Z ω a T Q G D)
    (appended : Js_cover_appended_exchanges_d Z t s Q E L L' Ebar Wbar κ)
    (cRow : Rd_entry_d a c Q) (tw : M.TransitiveSet W) (cw : Smem_d (kp_pair_l (ZF.modelsKP Z)) c W R)
    (tn : M.TransitiveSet N) (tv : M.TransitiveSet V)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω N A V B π) (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) N π critPoint critImage)
    (hull : M.IsRangeOf (kp_pair_l (ZF.modelsKP Z)) H π)
    (contains : ∀ x, (x = ν ∨ M.mem x ν) → M.mem x H)
    (closed : Ec_closed_d ν H)
    (tbar : M.TransitiveSet Wbar) (abar : Sc_algebra_d Wbar) (aw : Sc_algebra_d W)
    (weaselImage : Rd_entry_d Wbar W π) (cutImage : Rd_entry_d κ κ' π)
    (stable : ∀ μ (μW : M.mem μ W), M.mem μ κ' → M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) ν μ →
      ¬ Measurable_d (rt_pair_l tw ⟨⟨μ, μW⟩⟩ Z.1 aw.pair) ⟨μ, μW⟩) :
    ∀ i cut η, Rd_entry_d i cut L' →
      ((i = a ∧ M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) ν η ∧
        ∃ δ, Js_internal_cardinal_successor_d Z W η δ ∧ (δ = cut ∨ M.mem δ cut)) ∨
      (∃ d P S j γ Γ η₀ δ κleg K FamLen F,
        Rd_entry_d i d Q ∧ M.TransitiveSet P ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) d P S ∧
        It_map_d G a i j ∧
        Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K W R ∧ Em_source_d ω κ FamLen W F ∧
        Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ FamLen W F ∧ Ea_atoms_d ω κ FamLen F ∧
        En_source_d ω κ FamLen W F ∧ Ep_positive_d ω κ W F ∧
        M.IsOrdinal FamLen ∧ M.mem κ FamLen ∧
        It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω κ FamLen F c d j ∧ Rd_entry_d κ κleg j ∧
        Rd_entry_d γ Γ j ∧ Js_internal_cofinality_d W η₀ γ ∧
        Js_internal_cofinality_d P η Γ ∧
        Js_internal_cardinal_successor_d Z P η δ ∧
        (δ = cut ∨ M.mem δ cut) ∧ M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) ν η₀)) →
      ∃ ηWbar : M.mem η Wbar,
        ¬ Measurable_d (rt_pair_l tbar ⟨⟨η, ηWbar⟩⟩ Z.1 abar.pair) ⟨η, ηWbar⟩ := by
  intro i cut η exchange comparison
  rcases comparison with ⟨_, rootCf, δ, next, bound⟩ | successor
  · obtain ⟨cutBound, cutWbar, _⟩ := appended.cardinals i cut exchange
    have oCut : M.IsOrdinal cut :=
      cutBound.elim (fun eq => eq.symm ▸ appended.ordinal) appended.ordinal.mem
    obtain_dep ⟨_, _, ηW, _, nextCardinal⟩ := next
    have ηCut : M.mem η cut :=
      bound.elim (fun eq => eq ▸ nextCardinal.2.1)
        (fun lt => oCut.transitive δ lt η nextCardinal.2.1)
    have ηκ : M.mem η κ :=
      cutBound.elim (fun eq => eq ▸ ηCut)
        (fun lt => appended.ordinal.transitive cut lt η ηCut)
    have ηWbar := tbar cut cutWbar η ηCut
    obtain_dep ⟨j, identity, readIdentity⟩ :=
      smap_identity_l (kp_pair_l (ZF.modelsKP Z)) Z (c := c) (X := W) maps.omega
    have ηImage : Rd_entry_d η η j := (readIdentity η η).mpr ⟨ηW, rfl⟩
    obtain_dep ⟨_, seq⟩ := rootCf.2.1
    have continuous : ∀ y, M.mem y η →
        ∃ x z, M.mem x η ∧ Rd_entry_d x z j ∧ M.mem y z := by
      intro y yη
      obtain ⟨z, zη, yz⟩ := seq.isLimitOrdinal.2.2 y yη
      exact ⟨z, z, zη, (readIdentity z z).mpr ⟨tw η ηW z zη, rfl⟩, yz⟩
    have reflection : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) π N V := by
      obtain ⟨_, _, _, _, _, _, f⟩ := emb
      exact f.1.1
    have ηN := tn Wbar (reflection.input_mem_of_pairMember weaselImage) η ηWbar
    obtain_dep ⟨η', _, ηη'⟩ := reflection.2.2 η ηN
    exact ⟨ηWbar, js_cover_reflected_measurable_excluded_l Z maps.omega tw tw cw cw
      identity ηImage rootCf continuous tn tv emb crit hull contains closed
      tbar abar aw weaselImage ηη' cutImage ηκ ηWbar stable⟩
  obtain_dep ⟨d, P, S, j, γ, Γ, η₀, δ, κleg, K, FamLen, F,
    dRow, tp, cp, leg, source, family, coherent, atoms, normal, principal,
    famLenOrdinal, κFamLen, actual, criticalImage, γImage, initial, target,
    next, bound, initialCf⟩ := successor
  exact js_cover_appended_measurable_excluded_ultra_l Z
    (maps := maps) (appended := appended) (exchange := exchange)
    (cRow := cRow) (dRow := dRow) (tw := tw) (tp := tp) (cw := cw) (cp := cp)
    (leg := leg) (source := source) (family := family) (coherent := coherent)
    (atoms := atoms) (normal := normal) (principal := principal)
    (famLenOrdinal := famLenOrdinal) (κFamLen := κFamLen) (actual := actual)
    (criticalImage := criticalImage) (γImage := γImage) (initial := initial)
    (target := target) (next := next) (bound := bound) (initialCf := initialCf)
    (tn := tn) (tv := tv) (emb := emb) (crit := crit) (hull := hull)
    (contains := contains) (closed := closed) (tbar := tbar) (abar := abar)
    (aw := aw) (weaselImage := weaselImage) (cutImage := cutImage) (stable := stable)

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
