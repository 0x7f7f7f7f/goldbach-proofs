import Conjectures.YesMetaSetTheory.JensenSteelAppendedMeasurabilityCriticalUltrapower.PhalanxStabilityReflectedMeasures

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

theoremₛ js_cover_appended_exchange_successor_data_l
    {ω a T Q G D W R P S c d i j κ K FamLen F γ Γ η₀ : M.Domain}
    (maps : Js_phalanx_actual_maps_d Z ω a T Q G D)
    (cRow : Rd_entry_d a c Q) (dRow : Rd_entry_d i d Q)
    (tw : M.TransitiveSet W) (tp : M.TransitiveSet P)
    (cw : Smem_d (kp_pair_l (ZF.modelsKP Z)) c W R) (cp : Smem_d (kp_pair_l (ZF.modelsKP Z)) d P S) (leg : It_map_d G a i j)
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K W R) (family : Em_source_d ω κ FamLen W F)
    (coherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ FamLen W F) (atoms : Ea_atoms_d ω κ FamLen F)
    (normal : En_source_d ω κ FamLen W F) (principal : Ep_positive_d ω κ W F)
    (famLenOrdinal : M.IsOrdinal FamLen) (κFamLen : M.mem κ FamLen)
    (hκ : M.IsOrdinal κ) (actual : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω κ FamLen F c d j)
    (γImage : Rd_entry_d γ Γ j) (initial : Js_internal_cofinality_d W η₀ γ) :
    ∃ η κleg, Rd_entry_d η₀ η j ∧ Rd_entry_d κ κleg j ∧
      Js_internal_cofinality_d P η Γ ∧ Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) W j κ κleg := by
  have map := maps.typed a i j c W R d P S leg cRow dRow cw.1 cp.1
  obtain_dep ⟨η, _, ηImage⟩ := map.1.1.2.2 η₀ initial.member
  have target :=
    js_phalanx_internal_cofinality_image_l Z maps.omega tw tp cw cp map ηImage γImage initial
  obtain_dep ⟨κleg, _, criticalImage⟩ := map.1.1.2.2 κ source.cardinal_mem
  have legCrit := It_ultra_d.critical_source_l Z source family coherent atoms normal hκ
    famLenOrdinal principal κFamLen cw cp actual criticalImage
  exact ⟨η, κleg, ηImage, criticalImage, target, legCrit⟩

theoremₛ js_cover_appended_exchange_successor_measurable_excluded_l
    {ω a s t T Q G E L D L' Ebar Wbar κ W R P S c d i j γ Γ η₀ cut ν
      N V A B π H critPoint critImage κ' K FamLen F : M.Domain}
    (maps : Js_phalanx_actual_maps_d Z ω a T Q G D)
    (appended : Js_cover_appended_exchanges_d Z t s Q E L L' Ebar Wbar κ)
    (exchange : Rd_entry_d i cut L') (cRow : Rd_entry_d a c Q) (dRow : Rd_entry_d i d Q)
    (tw : M.TransitiveSet W) (tp : M.TransitiveSet P)
    (cw : Smem_d (kp_pair_l (ZF.modelsKP Z)) c W R) (cp : Smem_d (kp_pair_l (ZF.modelsKP Z)) d P S) (leg : It_map_d G a i j)
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K W R) (family : Em_source_d ω κ FamLen W F)
    (coherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ FamLen W F) (atoms : Ea_atoms_d ω κ FamLen F)
    (normal : En_source_d ω κ FamLen W F) (principal : Ep_positive_d ω κ W F)
    (famLenOrdinal : M.IsOrdinal FamLen) (κFamLen : M.mem κ FamLen)
    (actual : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω κ FamLen F c d j)
    (γImage : Rd_entry_d γ Γ j) (initial : Js_internal_cofinality_d W η₀ γ)
    (initialCf : M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) ν η₀)
    (tn : M.TransitiveSet N) (tv : M.TransitiveSet V)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω N A V B π) (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) N π critPoint critImage)
    (hull : M.IsRangeOf (kp_pair_l (ZF.modelsKP Z)) H π)
    (contains : ∀ x, (x = ν ∨ M.mem x ν) → M.mem x H)
    (closed : Ec_closed_d ν H)
    (tbar : M.TransitiveSet Wbar) (abar : Sc_algebra_d Wbar) (aw : Sc_algebra_d W)
    (weaselImage : Rd_entry_d Wbar W π) (cutImage : Rd_entry_d κ κ' π)
    (stable : ∀ μ (μW : M.mem μ W), M.mem μ κ' → M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) ν μ →
      ¬ Measurable_d (rt_pair_l tw ⟨⟨μ, μW⟩⟩ Z.1 aw.pair) ⟨μ, μW⟩) :
    ∃ η κleg, Rd_entry_d η₀ η j ∧ Rd_entry_d κ κleg j ∧
      Js_internal_cofinality_d P η Γ ∧ Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) W j κ κleg ∧
      ∀ δ, Js_internal_cardinal_successor_d Z P η δ →
        (δ = cut ∨ M.mem δ cut) →
        ∃ ηWbar : M.mem η Wbar,
          ¬ Measurable_d (rt_pair_l tbar ⟨⟨η, ηWbar⟩⟩ Z.1 abar.pair) ⟨η, ηWbar⟩ := by
  obtain_dep ⟨η, κleg, ηImage, criticalImage, target, legCrit⟩ :=
    js_cover_appended_exchange_successor_data_l Z
      (maps := maps) (cRow := cRow) (dRow := dRow)
      (tw := tw) (tp := tp) (cw := cw) (cp := cp) (leg := leg)
      (source := source) (family := family) (coherent := coherent)
      (atoms := atoms) (normal := normal) (principal := principal)
      (famLenOrdinal := famLenOrdinal) (κFamLen := κFamLen)
      (hκ := appended.ordinal) (actual := actual)
      (γImage := γImage) (initial := initial)
  refine ⟨η, κleg, ηImage, criticalImage, target, legCrit, ?_⟩
  intro δ next bound
  exact js_cover_appended_measurable_excluded_critical_l Z
    (maps := maps) (appended := appended) (exchange := exchange)
    (cRow := cRow) (dRow := dRow) (tw := tw) (tp := tp)
    (cw := cw) (cp := cp) (leg := leg) (legCrit := legCrit)
    (γImage := γImage) (initial := initial) (target := target)
    (next := next) (bound := bound) (initialCf := initialCf)
    (tn := tn) (tv := tv) (emb := emb) (crit := crit) (hull := hull)
    (contains := contains) (closed := closed) (tbar := tbar) (abar := abar)
    (aw := aw) (weaselImage := weaselImage) (cutImage := cutImage) (stable := stable)

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
