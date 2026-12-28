import Conjectures.YesMetaSetTheory.JensenSteelSpecialPhalanxActualLimit.SpecialPhalanxCopyActualLimit

/-! # §5.22 从复制树的选定极限枝回拉原坏树枝

比较复制表的旧树序，从上方极限行的共尾前驱分离出一条共尾枝。
同一个集合是原树的共尾枝，并沿实际极限行取得原枝的良基直接极限。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 上方枝与原树在旧前缀同步时，同一个集合已经是原树共尾枝。 -/
private theoremₛ js_cover_copy_same_branch_l
    {s T U b : M.Domain}
    (upperBranch : It_branch_d s U b)
    (sync : ∀ i j, M.mem j s → (Rd_entry_d i j T ↔ Rd_entry_d i j U)) :
    It_branch_d s T b := by
  refine ⟨upperBranch.subset, ?_, ?_, upperBranch.cofinal⟩
  · intro i j hi hj
    exact (upperBranch.chain i j hi hj).imp
      (fun edge => (sync i j (upperBranch.subset j hj)).mpr edge)
      (fun edge => (sync j i (upperBranch.subset i hi)).mpr edge)
  · intro i j edge hj
    exact upperBranch.down i j
      ((sync i j (upperBranch.subset j hj)).mp edge) hj

/-- 从实际复制表和按行根序同步构造原坏树共尾枝，并取得其良基极限证书。
    原枝和原良基性都不是前提；二者分别由上方选定枝及实际极限行产生。 -/
theoremₛ js_cover_copy_bad_branch_l
    {ω a s T Q G E Applied Degree N L D
      α' T' Q' G' E' Applied' Degree' N' L' D' F d' Y' S' : M.Domain}
    (tree : Js_phalanx_tables_d Z a s T Q G E Applied Degree N L D)
    (maps : Js_phalanx_actual_maps_d Z ω a T Q G D)
    (limit : M.IsLimitOrdinal s)
    (finiteDrops : ∃ Δ, Finite_d (kp_pair_l (ZF.modelsKP Z)) ω Δ ∧
      ∀ i, M.mem i Δ ↔ M.mem i s ∧ Rd_entry_d i s T' ∧ M.mem i D)
    (literal : ∀ i c, Rd_entry_d i c Q → It_mem_d (kp_pair_l (ZF.modelsKP Z)) c)
    (upperTree : Js_phalanx_tables_d Z a α' T' Q' G' E' Applied' Degree' N' L' D')
    (upperMaps : Js_phalanx_actual_maps_d Z ω a T' Q' G' D')
    (hs : M.mem s α')
    (steps : ∀ i j, M.mem j s → M.mem a j → M.SuccessorOf j i →
      Js_cover_copy_successor_d T T' D D' j)
    (limits : ∀ δ, M.mem δ s → M.mem a δ → M.IsLimitOrdinal δ → ∀ i, M.mem i δ →
      ∃ j, M.mem j δ ∧ Rd_entry_d j δ T ∧ Rd_entry_d j δ T' ∧ (i = j ∨ M.mem i j))
    (upperCofinal : ∀ i, M.mem i s →
      ∃ j, M.mem j s ∧ Rd_entry_d j s T' ∧ (i = j ∨ M.mem i j))
    (dropSteps : ∀ r, M.mem r D' → ∃ i, M.SuccessorOf r i)
    (coverage : It_limit_d T' Q' G' s)
    (upperLiteral : ∀ i c, Rd_entry_d i c Q' → It_mem_d (kp_pair_l (ZF.modelsKP Z)) c)
    (row : Rd_entry_d s d' Q') (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d' Y' S')
    (copy : Js_cover_copy_rows_d Z ω s Q G Q' G' F) :
    ∃ b B' P' B J A p H R q C V d Y S e r P j,
      (∀ i, M.mem i b ↔ M.mem i s ∧ Rd_entry_d i s T') ∧
      It_branch_d s T b ∧
      (∀ i, M.mem i B' ↔ Js_phalanx_limit_index_d a b T' D' i) ∧
      It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω B' Q' G' d' Y' S' P' ∧
      (∀ i f, Rd_entry_d i f P' ↔ M.mem i s ∧ It_map_d G' i s f) ∧
      (∀ i, M.mem i B ↔ Js_phalanx_limit_index_d a b T D i) ∧
      M.MemberSubset B B' ∧
      (∀ i k, Rd_entry_d i k J ↔ M.mem i B ∧ M.mem k B ∧ Rd_entry_d i k T) ∧
      It_system_d B J Q G A p H R ∧ Di_limit_d A p H R q C V ∧ Di_classes_d A H q ∧
      Wf_rel_d C V ∧ Wc_graph_d C V e ∧ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) e C Y ∧
      Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S ∧ M.TransitiveSet Y ∧ Di_limit_d A p H R r Y S ∧ It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω B Q G d Y S P ∧
      (∀ t y, Rd_entry_d t y r ↔ M.mem t A ∧ ∃ z, Rd_entry_d t z q ∧ Rd_entry_d z y e) ∧
      (∀ i f, Rd_entry_d i f P ↔ M.mem i B ∧ It_project_d r i f) ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω d d' Y Y' j ∧
      ∀ i f u v x x' y y', Rd_entry_d i f P → Rd_entry_d i u F → Rd_entry_d i v P' →
        Rd_entry_d x y f → Rd_entry_d x x' u → Rd_entry_d x' y' v → Rd_entry_d y y' j := by
  have sync := js_cover_copy_order_l Z tree upperTree
    (upperTree.order.ordinal.transitive s hs) steps limits
  obtainₛ b, upperRead := ⟪i ∈ s | Rd_entry_d(i, s, T')⟫
  have selected i (hi : M.mem i s) :
      ∃ j, M.mem j b ∧ Rd_entry_d j s T' ∧ (i = j ∨ M.mem i j) := by
    obtain_dep ⟨j, hj, edge, above⟩ := upperCofinal i hi
    exact ⟨j, (upperRead j).mpr ⟨hj, edge⟩, edge, above⟩
  have upperBranch : It_branch_d s T' b := by
    refine ⟨fun i hi => ((upperRead i).mp hi).1, ?_, ?_, ?_⟩
    · intro i j hi hj
      exact upperTree.order.chain i j s ((upperRead i).mp hi).2 ((upperRead j).mp hj).2
    · intro i j edge hj
      have ⟨hjs, js⟩ := (upperRead j).mp hj
      have is : M.mem i s := (upperTree.order.forward i j edge).elim
        (fun eq => eq.symm ▸ hjs) (fun ij => limit.1.transitive j hjs i ij)
      exact (upperRead i).mpr ⟨is, upperTree.order.trans i j s edge js⟩
    · intro i hi
      obtain_dep ⟨j, hj, _, above⟩ := selected i hi
      exact ⟨j, hj, above⟩
  have branch := js_cover_copy_same_branch_l upperBranch sync
  obtain_dep ⟨Δ, finite, drops⟩ := finiteDrops
  have readDrop i : M.mem i Δ ↔ M.mem i b ∧ M.mem i D :=
    (drops i).trans ⟨fun ⟨hi, edge, drop⟩ => ⟨(upperRead i).mpr ⟨hi, edge⟩, drop⟩,
      fun ⟨hi, drop⟩ => ⟨((upperRead i).mp hi).1, ((upperRead i).mp hi).2, drop⟩⟩
  have onBranch : Js_cover_copy_rows_d Z ω b Q G Q' G' F :=
    ⟨copy.function, fun i hi => copy.total i (upperBranch.subset i hi), copy.typed,
      fun i j f hi hj => copy.square i j f
        (upperBranch.subset i hi) (upperBranch.subset j hj)⟩
  obtain_dep ⟨B', P', B, J, A, p, H, R, q, C, V, d, Y, S, e, r, P, j,
    readB', upperCone, incoming, readB, inside, readJ, system, lowerLimit, classes,
    wf, graph, bijection, source, transitive, targetLimit, cone, readr, readP,
    factor, square⟩ :=
    js_cover_special_copy_actual_limit_l Z tree maps limit branch finite readDrop literal
      upperTree upperMaps hs steps limits selected dropSteps coverage upperLiteral row target onBranch
  exact ⟨b, B', P', B, J, A, p, H, R, q, C, V, d, Y, S, e, r, P, j,
    upperRead, branch, readB', upperCone, incoming, readB, inside, readJ,
    system, lowerLimit, classes, wf, graph, bijection, source, transitive, targetLimit,
    cone, readr, readP, factor, square⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
