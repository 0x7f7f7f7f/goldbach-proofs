import YesMetaZFC.SetTheory.LargeCardinal.Extender.CriticalPoint
import Conjectures.YesMetaSetTheory.JensenSteelCoverReflectedRootStability.PhalanxCoverAppendStability

/-! # Claim 5.5 的临界点回读

追加根上的稳定性只需要原腿在共尾点处的范围共尾性。若原腿来自实际的
长扩张子超幂，且追加交换表的截点就是该超幂的临界点，则共尾定义域及其
以下序数都被固定；共尾定义域由原共尾数证书为极限序数。因此范围共尾性
不再作为独立前提输入。

可测性仍由已有的反射根排除定理读回稳定 collapsing weasel。本文件不改动
原声明，只提供两个更直接的消费者：一个接收临界点证书，另一个从实际
`It_ultra_d` 派生该证书。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

include Z in
private theoremₛ js_reflected_measure_internal_cf_unique_l {P η η' γ : M.Domain}
    (left : Js_internal_cofinality_d P η γ) (right : Js_internal_cofinality_d P η' γ) : η = η' := by
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) left.ordinal right.ordinal with eq | lt | gt
  · exact eq
  · obtain_dep ⟨f, fP, cofinal⟩ := left.cofinal
    exact (right.least η f lt fP cofinal).elim
  · obtain_dep ⟨f, fP, cofinal⟩ := right.cofinal
    exact (left.least η' f gt fP cofinal).elim

/-- 临界点证书替代追加根稳定性中的独立范围共尾性前提。

`η₀` 被送到 `η`，而交换表的上界给出 `η < κ`。单调性故给 `η₀ ≤ η`，
临界点固定性再给 `η₀ = η`。原共尾数证书此时说明 `η` 是极限序数，所以
每个 `y < η` 都落在某个被固定的 `z < η` 中。
-/
theoremₛ js_cover_appended_measurable_excluded_critical_l
    {ω a s t T Q G E L D L' Ebar Wbar κ W R P S c d i j γ Γ η₀ η δ cut ν
      N V A B π H critPoint critImage κ' κleg : M.Domain}
    (maps : Js_phalanx_actual_maps_d Z ω a T Q G D)
    (appended : Js_cover_appended_exchanges_d Z t s Q E L L' Ebar Wbar κ)
    (exchange : Rd_entry_d i cut L') (cRow : Rd_entry_d a c Q) (dRow : Rd_entry_d i d Q)
    (tw : M.TransitiveSet W) (tp : M.TransitiveSet P)
    (cw : Smem_d (kp_pair_l (ZF.modelsKP Z)) c W R) (cp : Smem_d (kp_pair_l (ZF.modelsKP Z)) d P S) (leg : It_map_d G a i j)
    (legCrit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) W j κ κleg)
    (γImage : Rd_entry_d γ Γ j) (initial : Js_internal_cofinality_d W η₀ γ)
    (target : Js_internal_cofinality_d P η Γ) (next : Js_internal_cardinal_successor_d Z P η δ)
    (bound : δ = cut ∨ M.mem δ cut)
    (initialCf : M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) ν η₀)
    (tn : M.TransitiveSet N) (tv : M.TransitiveSet V)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω N A V B π) (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) N π critPoint critImage)
    (hull : M.IsRangeOf (kp_pair_l (ZF.modelsKP Z)) H π) (contains : ∀ x, (x = ν ∨ M.mem x ν) → M.mem x H)
    (closed : Ec_closed_d ν H)
    (tbar : M.TransitiveSet Wbar) (abar : Sc_algebra_d Wbar) (aw : Sc_algebra_d W)
    (weaselImage : Rd_entry_d Wbar W π) (cutImage : Rd_entry_d κ κ' π)
    (stable : ∀ μ (μW : M.mem μ W), M.mem μ κ' → M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) ν μ →
      ¬ Measurable_d (rt_pair_l tw ⟨⟨μ, μW⟩⟩ Z.1 aw.pair) ⟨μ, μW⟩) :
    ∃ ηWbar : M.mem η Wbar,
      ¬ Measurable_d (rt_pair_l tbar ⟨⟨η, ηWbar⟩⟩ Z.1 abar.pair) ⟨η, ηWbar⟩ := by
  have map := maps.typed a i j c W R d P S leg cRow dRow cw.1 cp.1
  obtain_dep ⟨e, _, ηe⟩ := map.1.1.2.2 η₀ initial.member
  have imageCf := js_phalanx_internal_cofinality_image_l Z maps.omega tw tp cw cp map ηe γImage initial
  have same := js_reflected_measure_internal_cf_unique_l Z imageCf target
  have ηImage : Rd_entry_d η₀ η j := same ▸ ηe
  obtain ⟨cutBound, cutWbar, _⟩ := appended.cardinals i cut exchange
  have oCut : M.IsOrdinal cut := cutBound.elim (fun eq => eq.symm ▸ appended.ordinal) appended.ordinal.mem
  obtain_dep ⟨_, _, _, _, nextCardinal⟩ := next
  have ηδ : M.mem η δ := nextCardinal.2.1
  have ηCut : M.mem η cut := bound.elim (fun eq => eq ▸ ηδ) (fun lt => oCut.transitive δ lt η ηδ)
  have ηκ : M.mem η κ := cutBound.elim (fun eq => eq ▸ ηCut)
    (fun lt => appended.ordinal.transitive cut lt η ηCut)
  have sub := Smap_d.ordinal_le_l Z maps.omega tw tp cw cp map ηImage initial.ordinal
  have jf := fn0_function_l (ZF.modelsKP Z) (fn0_of_function_l (ZF.modelsKP Z) map.1.1)
  have η₀η : η₀ = η := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) initial.ordinal target.ordinal with eq | lt | gt
    · exact eq
    · have η₀κ : M.mem η₀ κ := legCrit.ordinal.transitive η ηκ η₀ lt
      have fixed := legCrit.fixed η₀ η₀κ
      exact (jf.1.2 η₀ η η₀ ηImage fixed).symm
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) η (sub η gt)).elim
  obtain_dep ⟨_, seq⟩ := initialCf.2.1
  have ηLimit : M.IsLimitOrdinal η := by
    simpa only [η₀η] using seq.isLimitOrdinal
  have continuous : ∀ y, M.mem y η → ∃ x z, M.mem x η₀ ∧ Rd_entry_d x z j ∧ M.mem y z := by
    intro y yη
    obtain ⟨z, zη, yz⟩ := ηLimit.2.2 y yη
    have zη₀ : M.mem z η₀ := by simpa only [η₀η] using zη
    have zκ : M.mem z κ := legCrit.ordinal.transitive η ηκ z zη
    exact ⟨z, z, zη₀, legCrit.fixed z zκ, yz⟩
  have ηWbar := tbar cut cutWbar η ηCut
  have reflection : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) π N V := by
    obtain ⟨_, _, _, _, _, _, f⟩ := emb
    exact f.1.1
  have ηN := tn Wbar (reflection.input_mem_of_pairMember weaselImage) η ηWbar
  obtain_dep ⟨η', _, ηη'⟩ := reflection.2.2 η ηN
  exact ⟨ηWbar, js_cover_reflected_measurable_excluded_l Z maps.omega tw tp cw cp map ηImage initialCf
    continuous tn tv emb crit hull contains closed tbar abar aw weaselImage ηη' cutImage ηκ ηWbar stable⟩

/-- 实际长扩张子超幂自动提供追加根稳定性所需的临界点证书。

该消费者不另接 `Wd_crit_d`，也不另接范围共尾性；它只保留实际超幂的
源、测度族、相干性、原子性、正规性、正主测度条款和临界点像。
-/
theoremₛ js_cover_appended_measurable_excluded_ultra_l
    {ω a s t T Q G E L D L' Ebar Wbar κ W R P S c d i j γ Γ η₀ η δ cut ν
      N V A B π H critPoint critImage κ' κleg K FamLen F : M.Domain}
    (maps : Js_phalanx_actual_maps_d Z ω a T Q G D)
    (appended : Js_cover_appended_exchanges_d Z t s Q E L L' Ebar Wbar κ)
    (exchange : Rd_entry_d i cut L') (cRow : Rd_entry_d a c Q) (dRow : Rd_entry_d i d Q)
    (tw : M.TransitiveSet W) (tp : M.TransitiveSet P)
    (cw : Smem_d (kp_pair_l (ZF.modelsKP Z)) c W R) (cp : Smem_d (kp_pair_l (ZF.modelsKP Z)) d P S) (leg : It_map_d G a i j)
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K W R) (family : Em_source_d ω κ FamLen W F)
    (coherent : Ec_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ FamLen W F) (atoms : Ea_atoms_d ω κ FamLen F)
    (normal : En_source_d ω κ FamLen W F) (principal : Ep_positive_d ω κ W F)
    (famLenOrdinal : M.IsOrdinal FamLen) (κFamLen : M.mem κ FamLen)
    (actual : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω κ FamLen F c d j) (criticalImage : Rd_entry_d κ κleg j)
    (γImage : Rd_entry_d γ Γ j) (initial : Js_internal_cofinality_d W η₀ γ)
    (target : Js_internal_cofinality_d P η Γ) (next : Js_internal_cardinal_successor_d Z P η δ)
    (bound : δ = cut ∨ M.mem δ cut)
    (initialCf : M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) ν η₀)
    (tn : M.TransitiveSet N) (tv : M.TransitiveSet V)
    (emb : Spred_emb_d (kp_pair_l (ZF.modelsKP Z)) ω N A V B π) (crit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) N π critPoint critImage)
    (hull : M.IsRangeOf (kp_pair_l (ZF.modelsKP Z)) H π) (contains : ∀ x, (x = ν ∨ M.mem x ν) → M.mem x H)
    (closed : Ec_closed_d ν H)
    (tbar : M.TransitiveSet Wbar) (abar : Sc_algebra_d Wbar) (aw : Sc_algebra_d W)
    (weaselImage : Rd_entry_d Wbar W π) (cutImage : Rd_entry_d κ κ' π)
    (stable : ∀ μ (μW : M.mem μ W), M.mem μ κ' → M.IsCofinality (kp_pair_l (ZF.modelsKP Z)) ν μ →
      ¬ Measurable_d (rt_pair_l tw ⟨⟨μ, μW⟩⟩ Z.1 aw.pair) ⟨μ, μW⟩) :
    ∃ ηWbar : M.mem η Wbar,
      ¬ Measurable_d (rt_pair_l tbar ⟨⟨η, ηWbar⟩⟩ Z.1 abar.pair) ⟨η, ηWbar⟩ := by
  have legCrit : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) W j κ κleg :=
    It_ultra_d.critical_source_l Z source family coherent atoms normal appended.ordinal
      famLenOrdinal principal κFamLen cw cp actual criticalImage
  exact js_cover_appended_measurable_excluded_critical_l Z
    (maps := maps) (appended := appended) (exchange := exchange) (cRow := cRow) (dRow := dRow)
    (tw := tw) (tp := tp) (cw := cw) (cp := cp) (leg := leg) (legCrit := legCrit)
    (γImage := γImage) (initial := initial) (target := target) (next := next) (bound := bound)
    (initialCf := initialCf) (tn := tn) (tv := tv) (emb := emb) (crit := crit) (hull := hull)
    (contains := contains) (closed := closed) (tbar := tbar) (abar := abar) (aw := aw)
    (weaselImage := weaselImage) (cutImage := cutImage) (stable := stable)

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
