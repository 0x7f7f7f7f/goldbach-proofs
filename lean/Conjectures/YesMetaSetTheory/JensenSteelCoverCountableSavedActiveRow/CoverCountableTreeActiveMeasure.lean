import Conjectures.YesMetaSetTheory.JensenSteelCoverCountableSavedActiveRow.CoverCountableTreeSelectedTest
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxHeightFromOriginalExtender.PhalanxOwnerPowers
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.StepSyntax

/-! # §5.22 原后继活动行上的测度读回

原载荷确定所属模型的局部扩张子。用原有限幂的相对幂集读取全部测度，
从其图得到确切的支撑定义域和分量值域，再兑现同一活动行的测度查询。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 原活动后继的测度图定义在拥有者内的整个有限支撑空间上，其精确值域
也属于拥有者。已有相对幂集由原活动局部性构造。 -/
theoremₛ js_cover_countable_active_family_l
    {ω T Q G E i s c X R K p κ L F : M.Domain}
    (step : It_step_d Z ω T Q G E i s) (models : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) Q) (moves : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) E)
    (ic : Rd_entry_d i c Q) (ip : Rd_entry_d i p E)
    (model : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω K X R)
    (payload : It_payload_d p κ L F) :
    ∃ k d b j S W, It_pred_d T k s ∧ Rd_entry_d k d Q ∧ Rd_entry_d s b Q ∧ It_map_d G k s j ∧
      It_active_d Z ω c d b j p ∧ It_local_d (kp_pair_l (ZF.modelsKP Z)) ω X R κ L F ∧ M.mem F X ∧
      M.mem S X ∧ Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω L S ∧ M.mem W X ∧ M.IsRangeOf (kp_pair_l (ZF.modelsKP Z)) W F ∧
      Em_source_d ω κ L X F ∧ Fn0_d S W F := by
  obtain_dep ⟨k, c', d, b, j, p', pred, ic', kd, sb, edge, ip', kind⟩ := step
  have eqC := models.2 i c' c ic' ic
  have eqP := moves.2 i p' p ip' ip
  subst c' p'
  have active : It_active_d Z ω c d b j p := by
    rcases kind with ⟨empty, _⟩ | active
    · obtain_dep ⟨r, pair, _⟩ := payload
      obtain_dep ⟨u, hu, _⟩ := (kpair_union_l M pair r).mpr (Or.inr rfl)
      exact (empty u hu).elim
    · exact active
  have loc := active.local_mem_l Z owner.omega owner.transitive model payload
  obtain_dep ⟨_, _, LL, fX, _⟩ := (it_local_mem_l (kp_pair_l (ZF.modelsKP Z)) ⟨c, model⟩).mp loc
  obtain_dep ⟨S, sX, support⟩ := (owner.sequences_l (ZF.modelsKP Z)).1 L LL
  obtain_dep ⟨W, wX, range⟩ := sc_range_source_l Z owner.omega owner.transitive model owner.theory fX
  have family := loc.measures_l Z owner.omega (owner.read_source_l Z) owner.code owner.theory
    (js_phalanx_owner_finite_powers_l Z owner loc)
  have total a (ha : M.mem a S) : ∃ U, M.mem U W ∧ Rd_entry_d a U F := by
    obtain_dep ⟨n, hn, fa⟩ := (support a).mp ha
    obtain_dep ⟨U, au⟩ := family.total n a hn (fn0_of_function_l (ZF.modelsKP Z) fa)
    exact ⟨U, (range U).mpr ⟨a, au⟩, au⟩
  have domain : M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) S F := by
    intro a
    refine ⟨fun ha => (total a ha).imp (fun _ h => h.2), ?_⟩
    rintro ⟨U, au⟩
    obtain_dep ⟨n, _, hn, fa, _, _⟩ := family.measure a U au
    exact (support a).mpr ⟨n, hn, fn0_function_l (ZF.modelsKP Z) fa⟩
  have graph := loc.function_l Z owner.transitive (owner.algebra_l (ZF.modelsKP Z)).pair owner.code
  exact ⟨k, d, b, j, S, W, pred, kd, sb, edge, active, loc, fX, sX, support, wX, range, family,
    fn0_of_function_l (ZF.modelsKP Z) ⟨graph, domain, total⟩⟩

/-- 当根图中的测度族正是原后继载荷时，支撑和值域的识别足以兑现查询。
返回同一原活动箭头上的实际分量、相对测度和由共同回拉保存的正负判定。 -/
theoremₛ js_cover_countable_active_step_test_l
    {ω T Q G E i s c X R K p κ L F S W x₀ x₁ x₂ j₀ j₁ a x : M.Domain}
    {upperTruth : Prop}
    (step : It_step_d Z ω T Q G E i s) (models : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) Q) (moves : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) E)
    (ic : Rd_entry_d i c Q) (ip : Rd_entry_d i p E)
    (model : Smem_d (kp_pair_l (ZF.modelsKP Z)) c X R) (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω K X R)
    (payload : It_payload_d p κ L F) (support : Fseq_space_d (kp_pair_l (ZF.modelsKP Z)) ω L S) (range : M.IsRangeOf (kp_pair_l (ZF.modelsKP Z)) W F)
    (measured : Js_countable_selected_measure_d x₀ x₁ x₂ j₀ j₁ S W upperTruth)
    (va : Rd_entry_d x₀ a j₀) (vF : Rd_entry_d x₁ F j₀) (vx : Rd_entry_d x₂ x j₁) :
    ∃ k d b j U n D, It_pred_d T k s ∧ Rd_entry_d k d Q ∧ Rd_entry_d s b Q ∧ It_map_d G k s j ∧
      It_active_d Z ω c d b j p ∧ Rd_entry_d x₂ x j₀ ∧ Rd_entry_d a U F ∧
      M.mem n ω ∧ Fn0_d n L a ∧ Ep_space_d κ n D ∧ Sf_ultra_d X D U ∧ (M.mem x U ↔ upperTruth) := by
  obtain_dep ⟨k, d, b, j, S', W', pred, kd, sb, edge, active, _, _, _, sp, _, ran, family, graph⟩ :=
    js_cover_countable_active_family_l Z step models moves ic ip model owner payload
  have eS := Z.1.eq_of_same_members S' S (fun a => (sp a).trans (support a).symm)
  have eW := ran.eq Z.1 range
  subst S' W'
  obtain_dep ⟨U, both, au, truth⟩ := measured a F x va vF vx graph
  obtain_dep ⟨n, D, hn, fa, space, ultra⟩ := family.measure a U au
  exact ⟨k, d, b, j, U, n, D, pred, kd, sb, edge, active, both, au, hn, fa, space, ultra, truth⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
