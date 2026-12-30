import Conjectures.YesMetaSetTheory.JensenSteelStrictRankRelativePowerNumbering.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverLeastWitnessLimitActiveTopSuccessor
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.WorkingApply

/-! # Claim 5.4：极限活动行的稳定尾恢复

本叶只处理不掉落且稳定尾已坍塌的情形。实际极限行由 `It_limit_d` 的直极限
定理恢复；稳定尾中的同一模型码给出背景隶属呈示。实际枝映射与交换方块
保存在恢复证书中，随后由 Round 93 的原生极限应用直接消费。 -/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Stacking

universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)

/-- 稳定尾坍塌后的实际极限行证书。`system` 保留覆盖与余尾腿，`commute`
    保留实际枝图之间的交换方块，`stable` 保留已经坍塌到极限行的尾腿。 -/
structure Js_least_witness_limit_active_row_recovery_d
    (ω α ξ T Q G d Y S τ Ξ W : M.Domain) : Prop where
  succ : M.SuccessorOf α ξ
  row : Rd_entry_d ξ d Q
  mem : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) d Y S
  system : Js_least_witness_limit_system_d (ZFC.models_zf_l CM) ω α ξ T Q G d Y S τ Ξ W
  commute : ∀ ξ₀ η i m A B incoming j n C D incoming',
    M.mem ξ₀ Ξ → M.mem η Ξ → M.mem ξ₀ η →
    Js_least_witness_limit_leg_d (ZFC.models_zf_l CM) ω ξ T Q G d Y S W ξ₀ i m A B incoming →
    Js_least_witness_limit_leg_d (ZFC.models_zf_l CM) ω ξ T Q G d Y S W η j n C D incoming' →
    ∃ h, It_map_d G i j h ∧ It_comp_d h incoming' incoming
  stable : ∃ i m A B incoming,
    M.mem τ Ξ ∧
    Js_least_witness_limit_leg_d (ZFC.models_zf_l CM) ω ξ T Q G d Y S W τ i m A B incoming ∧
    Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) m Y S ∧ Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) m Y S

/-- 从实际覆盖直极限恢复顶行，再把稳定尾腿的模型码和背景隶属呈现给
    Round 93 的原生应用。这里不假设扩展或活动边已经存在。 -/
theoremₛ js_least_witness_limit_active_row_recovery_no_drop_l
    {ω α ξ T Q G d Y S τ Ξ W : M.Domain}
    (system : Js_least_witness_limit_system_d (ZFC.models_zf_l CM) ω α ξ T Q G d Y S τ Ξ W)
    (succ : M.SuccessorOf α ξ)
    (commute : ∀ ξ₀ η i m A B incoming j n C D incoming',
      M.mem ξ₀ Ξ → M.mem η Ξ → M.mem ξ₀ η →
      Js_least_witness_limit_leg_d (ZFC.models_zf_l CM) ω ξ T Q G d Y S W ξ₀ i m A B incoming →
      Js_least_witness_limit_leg_d (ZFC.models_zf_l CM) ω ξ T Q G d Y S W η j n C D incoming' →
      ∃ h, It_map_d G i j h ∧ It_comp_d h incoming' incoming)
    (stable : ∃ i m A B incoming,
      M.mem τ Ξ ∧
      Js_least_witness_limit_leg_d (ZFC.models_zf_l CM) ω ξ T Q G d Y S W τ i m A B incoming ∧
      Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) m Y S ∧ Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) m Y S) :
    Js_least_witness_limit_active_row_recovery_d CM ω α ξ T Q G d Y S τ Ξ W := by
  obtain_dep ⟨d₀, Y₀, V₀, _, _, _, _, _, _, _, row₀, model₀, _⟩ :=
    it_branch_limit_l (ZFC.models_zf_l CM) system.diagram system.limit_mem system.coverage
  have sameCode : d₀ = d :=
    system.diagram.model_function.2 ξ d₀ d row₀ system.row
  subst d₀
  obtain_dep ⟨i, m, A, B, incoming, hτ, leg, mem, model⟩ := stable
  have same : m = d := kpair_unique_l M (ZFC.models_zf_l CM).1 model.1 system.target.1
  subst m
  exact ⟨succ, row₀, mem, system, commute,
    ⟨i, d, A, B, incoming, hτ, leg, mem, model⟩⟩

/-- 在原树的极限行施加主动短扩张子。序数 `α` 是新添节点，前驱关系
    在扩展树中由添枝几何给出。 -/
theoremₛ js_least_witness_native_limit_active_row_application_no_drop_l
    {ω c₀ α ξ T Q G E H d X R Y S κ K K' L F τ Ξ W : M.Domain}
    (tree : It_pnice_d (ZFC.models_zf_l CM) ω c₀ α T Q G E H)
    (recovery : Js_least_witness_limit_active_row_recovery_d CM
      ω α ξ T Q G d Y S τ Ξ W)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) d X R)
    (owner : Ic_model_d (ZFC.models_zf_l CM) ω κ K X R)
    (source : Ic_model_d (ZFC.models_zf_l CM) ω κ K' Y S)
    (agree : Ea_agree_d ω κ Y X)
    (loc : It_local_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω X R κ L F)
    (strength : Ex_strength_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω κ L X F)
    (inacc : Sc_inaccessible_d ω X L)
    (above : ∀ i μ, Rd_entry_d i μ H → M.mem μ L) :
    ∃ β U Q' G' b j p,
      It_ultra_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω κ L F d b j ∧
      It_payload_d p κ L F ∧
      It_active_d (ZFC.models_zf_l CM) ω d d b j p ∧
      It_extension_d α ξ ξ T Q G E β U Q' G' E ∧
      It_pred_d U ξ α ∧
      Rd_entry_d α b Q' ∧ It_map_d G' ξ α j := by
  have my := recovery.mem
  have hL := inacc.limit_l (ZF.modelsKP (ZFC.models_zf_l CM)) owner.source.transitive
    (owner.source.algebra_l (ZF.modelsKP (ZFC.models_zf_l CM))).pair
  have localCopy := loc
  obtain_dep ⟨_, _, _, _, pre⟩ := (it_local_mem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) owner.source.code).mp localCopy
  simp only [ex_short_m, ex_pre_m, Formula.satisfies_conj_iff,
    Formula.satisfies_mem_iff] at pre
  have hκL : M.mem κ L := pre.1.2.2.2.2.1
  have hωL : M.mem ω L := hL.1.transitive κ hκL ω pre.1.2.2.1
  obtain_dep ⟨_, pₛ, cₛ, iₛ⟩ := owner.read_l (ZFC.models_zf_l CM)
  obtain_dep ⟨regular, sizes⟩ := iₛ L inacc
  obtain_dep ⟨_, _, b, j, _, _, target, ultra, ready, _, _, _, _, _, _⟩ :=
    source.apply_l CM owner.source (owner.closed.bounded_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM)))) pₛ cₛ
      (regular ω hωL) sizes agree my loc strength hL
  obtain_dep ⟨P, hP, power⟩ := pₛ K owner.source.finite.mem_l
  have reverse : Ea_agree_d ω κ X Y :=
    fun n D B hn hD hB => (agree n D B hn hD hB).symm
  have family := (loc.measures_l (ZFC.models_zf_l CM) owner.source.omega
    (owner.source.read_source_l (ZFC.models_zf_l CM)) owner.source.code owner.source.theory
    (sf_finite_power_l (ZFC.models_zf_l CM) owner.source.omega owner.source.transitive
      owner.source.code owner.source.theory (owner.source.finite_l (ZF.modelsKP (ZFC.models_zf_l CM)))
      hP power)).transfer_l reverse
  have coherent := (loc.coherent_l (ZFC.models_zf_l CM) (owner.source.read_source_l (ZFC.models_zf_l CM))
    owner.source.code).transfer_l (ZFC.models_zf_l CM) reverse
  obtain ⟨_, omegaSource⟩ := ready.source.rebase_l ready.source.omega_mem
    (fun _ h => h) (ready.source.cardinal_small.mono_mem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) target
      ready.source.omega_mem ready.source.below)
  obtain_dep ⟨p, payload, active⟩ := ultra.active_l (ZFC.models_zf_l CM)
    (owner.source.read_source_l (ZFC.models_zf_l CM)) mx owner.source.theory
    source.source my loc reverse family coherent
  obtain_dep ⟨β, U, Q', G', _, _, _, extension, hb, edge, _, _⟩ :=
    it_pnice_apply_l (ZFC.models_zf_l CM) tree recovery.succ recovery.row recovery.row mx owner.source.transitive payload active
      (it_source_mem_l (ZFC.models_zf_l CM) target omegaSource) strength inacc above
  have pureExtension : It_extension_d α ξ ξ T Q G E β U Q' G' E :=
    ⟨extension.1, extension.2.1, extension.2.2.1, extension.2.2.2.1,
      (fun _ _ h => h), (fun _ _ _ => Iff.rfl)⟩
  have different : ξ ≠ α := fun same =>
    KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l CM)) α (same ▸ recovery.succ.predecessor_mem)
  have oldEdge i : Rd_entry_d i ξ U ↔ Rd_entry_d i ξ T :=
    (extension.2.1 i ξ).trans ⟨fun edge => edge.elim id (fun h => (different h.1).elim), Or.inl⟩
  have pred : It_pred_d U ξ α := by
    refine ⟨recovery.succ.predecessor_mem, fun i => ?_⟩
    have read : Rd_entry_d i α U ↔ i = α ∨ Rd_entry_d i ξ T :=
      (extension.2.1 i α).trans
        ⟨fun edge => edge.elim
          (fun h => (KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l CM)) α
            (tree.tree.diagram.order.bound i α h).2).elim) And.right,
          fun h => Or.inr ⟨rfl, h⟩⟩
    exact read.trans (or_congr Iff.rfl (oldEdge i).symm)
  exact ⟨β, U, Q', G', b, j, p, ultra, payload, active,
    pureExtension, pred, hb, edge⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
