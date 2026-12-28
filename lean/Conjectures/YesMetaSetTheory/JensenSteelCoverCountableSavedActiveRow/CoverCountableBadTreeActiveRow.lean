import Conjectures.YesMetaSetTheory.JensenSteelCoverCountableSavedActiveRow.CoverCountableTestRootCofinalityBridge
import Conjectures.YesMetaSetTheory.JensenSteelCoverCountableSavedActiveRow.CoverCountableTreeActiveMeasure

/-! # §5.22 同一记录上的活动测度读回

活动步使用的测度图就是根图所读出的原载荷。选定查询的真值来自桥接表的
同一保存行，活动测度分量和该行上的正负判定一并给出。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 将桥接表的实际行交给原活动步。保存行的元组唯一性识别共同回拉所用的
见证，支撑定义域与值域的证书把查询与原载荷绑定。 -/
theoremₛ js_cover_countable_bad_tree_active_row_l
    {ω N V π L K K' Slots Rows Sroot A₀ B₀ A B Pool Saved f g j₀ j₁
      E₀ E₁ X₀ X₁ Y₀ Y₁ Gc Hr η ν η' Wbar
      T Q G E i s c X R Kowner p μ Λ F
      slot pRow Wrow x₀ x₁ x₂ i₀ i₁ i₂ a x : M.Domain}
    (tbar : M.TransitiveSet Wbar) (abar : Sc_algebra_d Wbar)
    (ηWbar : M.mem η Wbar)
    (bridge : Js_countable_test_root_cofinality_bridge_d Z
      ω N V π L K K' Slots Rows Sroot A₀ B₀ A B Pool Saved f g j₀ j₁
      E₀ E₁ X₀ X₁ Y₀ Y₁ Gc Hr η ν η' Wbar
      (tbar := tbar) (abar := abar) (ηWbar := ηWbar))
    (step : It_step_d Z ω T Q G E i s)
    (models : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) Q) (moves : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) E)
    (ic : Rd_entry_d i c Q) (ip : Rd_entry_d i p E)
    (model : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω Kowner X R)
    (payload : It_payload_d p μ Λ F)
    (v : Fin 26 → M.Domain)
    (row : Rd_entry_d slot pRow Rows) (saved : Rd_entry_d slot Wrow Saved)
    (pack : Rt_tuple_d v pRow)
    (xi₀ : Rd_entry_d x₀ i₀ E₀) (xi₁ : Rd_entry_d x₁ i₁ E₀) (xi₂ : Rd_entry_d x₂ i₂ E₁)
    (a₀ : Rd_entry_d i₀ (v 3) A₀) (a₁ : Rd_entry_d i₁ (v 4) A₀) (a₂ : Rd_entry_d i₂ (v 5) A₀)
    (h₀ : Rd_entry_d i₀ (v 12) Gc) (h₁ : Rd_entry_d i₁ (v 14) Gc) (h₂ : Rd_entry_d i₂ (v 16) Gc)
    (val₀ : Rd_entry_d x₀ a j₀) (val₁ : Rd_entry_d x₁ F j₀) (val₂ : Rd_entry_d x₂ x j₁)
    (common : M.mem x₂ Hr)
    (support : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω Λ (v 18)) (range : M.IsRangeOf (kp_pair_l (ZF.modelsKP Z)) (v 24) F) :
    ∃ k d b j U n D, ∃ w : Fin 8 → M.Domain,
      It_pred_d T k s ∧ Rd_entry_d k d Q ∧ Rd_entry_d s b Q ∧ It_map_d G k s j ∧
      It_active_d Z ω c d b j p ∧ Rd_entry_d x₂ x j₀ ∧ Rd_entry_d a U F ∧
      M.mem n ω ∧ Fn0_d n Λ a ∧ Ep_space_d μ n D ∧ Sf_ultra_d X D U ∧
      Rt_tuple_d w Wrow ∧ Js_countable_measure_record_d ω L K K' π v w ∧
      (M.mem x U ↔ Js_countable_measure_upper_d K' v w) := by
  obtain_dep ⟨w, wpack, layout, _, _⟩ := bridge.table.row slot pRow Wrow row saved v pack
  have selected : Js_countable_selected_measure_d x₀ x₁ x₂ j₀ j₁
      (v 18) (v 24) (Js_countable_measure_upper_d K' v w) := by
    intro a' F' x' va' vF' vx' family
    obtain_dep ⟨w', U, wpack', both, component, truth⟩ :=
      bridge.measured slot pRow Wrow row saved v pack x₀ x₁ x₂ i₀ i₁ i₂ a' F' x'
        xi₀ xi₁ xi₂ a₀ a₁ a₂ h₀ h₁ h₂ va' vF' vx' common family
    exact ⟨U, both, component, rt_tuple_inj_l wpack' wpack ▸ truth⟩
  obtain_dep ⟨k, d, b, j, U, n, D, pred, kd, sb, edge, active, both, component,
    hn, fn, space, ultra, truth⟩ :=
    js_cover_countable_active_step_test_l Z step models moves ic ip model owner payload
      support range selected val₀ val₁ val₂
  exact ⟨k, d, b, j, U, n, D, w, pred, kd, sb, edge, active, both, component,
    hn, fn, space, ultra, wpack, layout, truth⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
