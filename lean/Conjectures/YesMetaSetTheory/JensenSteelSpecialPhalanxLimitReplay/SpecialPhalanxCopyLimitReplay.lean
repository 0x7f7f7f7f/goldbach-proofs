import Conjectures.YesMetaSetTheory.JensenSteelSpecialPhalanxLimitReplay.SpecialPhalanxCopyActualLimit
import Conjectures.YesMetaSetTheory.JensenSteelSpecialPhalanxLimitReplay.SpecialPhalanxCopyBranchReplay
import Conjectures.YesMetaSetTheory.JensenSteelSpecialPhalanxLimitReplay.SpecialPhalanxCopyReplayRows
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxCanonicalLimitExtension.PhalanxLimitTableMerge
import Conjectures.YesMetaSetTheory.JensenSteelSpecialPhalanxLimitReplay.SpecialPhalanxCopyLimitPredicate

/-! # 特殊复制的实际极限回放

Jensen–Steel 5.16、MSS 3.17。上方策略已经选择极限行时，从该行读取
原枝，构造并追加同一原枝的良基极限，然后延长整张复制表。下一步
可在两棵实际树上读取这个极限作为操作拥有者。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 下方无需另行选择极限枝。复制表在旧前缀上有定义时，新极限
    两边的入腿和规范初等因子使它在扩大的整段上仍相容。 -/
theoremₛ js_cover_special_copy_replay_limit_l
    {ω a s T Q G E Applied Degree N L D
      α T' Q' G' E' Applied' Degree' N' L' D' F d' Y' S' : M.Domain}
    (k : M.Domain)
    (tree : Js_phalanx_tables_d Z a s T Q G E Applied Degree N L D)
    (maps : Js_phalanx_actual_maps_d Z ω a T Q G D)
    (limit : M.IsLimitOrdinal s)
    (finiteDrops : ∃ Δ, Finite_d (kp_pair_l (ZF.modelsKP Z)) ω Δ ∧
      ∀ i, M.mem i Δ ↔ M.mem i s ∧ Rd_entry_d i s T' ∧ M.mem i D)
    (literal : ∀ i c, Rd_entry_d i c Q → It_mem_d (kp_pair_l (ZF.modelsKP Z)) c)
    (upperTree : Js_phalanx_tables_d Z a α T' Q' G' E' Applied' Degree' N' L' D')
    (upperMaps : Js_phalanx_actual_maps_d Z ω a T' Q' G' D')
    (next : M.SuccessorOf α s)
    (steps : ∀ i j, M.mem j s → M.mem a j → M.SuccessorOf j i →
      Js_cover_copy_successor_d T T' D D' j)
    (limits : ∀ δ, M.mem δ s → M.mem a δ → M.IsLimitOrdinal δ → ∀ i, M.mem i δ →
      ∃ j, M.mem j δ ∧ Rd_entry_d j δ T ∧ Rd_entry_d j δ T' ∧ (i = j ∨ M.mem i j))
    (dropSteps : ∀ r, M.mem r D' → ∃ i, M.SuccessorOf r i)
    (coverage : It_limit_d T' Q' G' s)
    (upperLiteral : ∀ i c, Rd_entry_d i c Q' → It_mem_d (kp_pair_l (ZF.modelsKP Z)) c)
    (row : Rd_entry_d s d' Q') (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d' Y' S')
    (copy : Js_cover_copy_rows_d Z ω s Q G Q' G' F)
    (domain : M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) s F) :
    ∃ b U Qnew Gnew DegreeNew e Fnew B P B' P' d Y S j,
      (∀ i, M.mem i b ↔ M.mem i s ∧ Rd_entry_d i s T') ∧
      It_branch_d s T b ∧
      Js_phalanx_tables_d Z a α U Qnew Gnew E Applied DegreeNew N L D ∧
      Js_phalanx_actual_maps_d Z ω a U Qnew Gnew D ∧ It_limit_d U Qnew Gnew s ∧
      (∀ i c, Rd_entry_d i c Qnew → It_mem_d (kp_pair_l (ZF.modelsKP Z)) c) ∧
      (∀ i h, Rd_entry_d i h U ↔ Rd_entry_d i h T ∨ h = s ∧ (i = s ∨ M.mem i b)) ∧
      (∀ i c, Rd_entry_d i c Qnew ↔ Rd_entry_d i c Q ∨ i = s ∧ c = d) ∧
      (∀ i h f, It_map_d Gnew i h f ↔ It_finish_d s G P e i h f) ∧
      (∀ i n, Rd_entry_d i n DegreeNew ↔ Rd_entry_d i n Degree ∨ i = s ∧ n = k) ∧
      (∀ x y, Rd_entry_d x y e ↔ M.mem x Y ∧ x = y) ∧
      (∀ i, M.mem i B ↔ Js_phalanx_limit_index_d a b T D i) ∧
      M.MemberSubset B B' ∧ It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω B Q G d Y S P ∧
      (∀ i, M.mem i B' ↔ Js_phalanx_limit_index_d a b T' D' i) ∧
      It_cone_d (kp_pair_l (ZF.modelsKP Z)) ω B' Q' G' d' Y' S' P' ∧
      (∀ i v, Rd_entry_d i v P' ↔ M.mem i s ∧ It_map_d G' i s v) ∧
      Rd_entry_d s d Qnew ∧ Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S ∧ M.TransitiveSet Y ∧ Smap_d (kp_pair_l (ZF.modelsKP Z)) ω d d' Y Y' j ∧
      (∀ i f u v x x' y y', Rd_entry_d i f P → Rd_entry_d i u F → Rd_entry_d i v P' →
        Rd_entry_d x y f → Rd_entry_d x x' u → Rd_entry_d x' y' v → Rd_entry_d y y' j) ∧
      M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) α Fnew ∧ Js_cover_copy_rows_d Z ω α Qnew Gnew Q' G' Fnew ∧
      (∀ i p, Rd_entry_d i p Fnew ↔ Rd_entry_d i p F ∨ i = s ∧ p = j) ∧
      ∀ Mark Mark' A', M.IsSequenceOfLength (kp_pair_l (ZF.modelsKP Z)) Mark s →
        (∀ i u x x', M.mem i s → Rd_entry_d i u F → Rd_entry_d x x' u →
          (Js_cover_stage_mark_d Mark i x ↔ Js_cover_stage_mark_d Mark' i x')) →
        (∀ i v x' y', M.mem i s → It_map_d G' i s v → Rd_entry_d x' y' v →
          (Js_cover_stage_mark_d Mark' i x' ↔ M.mem y' A')) →
        ∃ A MarkNew, M.MemberSubset A Y ∧ M.IsSequenceOfLength (kp_pair_l (ZF.modelsKP Z)) MarkNew α ∧
          (∀ i H, Rd_entry_d i H MarkNew ↔ Rd_entry_d i H Mark ∨ i = s ∧ H = A) ∧
          (∀ x y, Rd_entry_d x y j → (M.mem x A ↔ M.mem y A')) ∧
          (∀ i f x y, Rd_entry_d i f P → Rd_entry_d x y f →
            (Js_cover_stage_mark_d Mark i x ↔ M.mem y A)) ∧
          ∀ y, M.mem y A ↔
            ∃ i f x, Rd_entry_d i f P ∧ Rd_entry_d x y f ∧ Js_cover_stage_mark_d Mark i x := by
  have hs := next.predecessor_mem
  have sync := js_cover_copy_order_l Z tree upperTree (upperTree.order.ordinal.transitive s hs) steps limits
  obtain_dep ⟨b, branch, readBranch⟩ := js_cover_copy_branch_of_limit_l Z tree.order upperTree.order hs limit sync
  obtain_dep ⟨Δ, finite, drops⟩ := finiteDrops
  have readDrop i : M.mem i Δ ↔ M.mem i b ∧ M.mem i D :=
    (drops i).trans ⟨fun ⟨hi, edge, drop⟩ => ⟨(readBranch i).mpr ⟨hi, edge⟩, drop⟩,
      fun ⟨hi, drop⟩ => ⟨((readBranch i).mp hi).1, ((readBranch i).mp hi).2, drop⟩⟩
  have selected i (hi : M.mem i s) : ∃ j, M.mem j b ∧ Rd_entry_d j s T' ∧ (i = j ∨ M.mem i j) := by
    obtain_dep ⟨j, hj, later⟩ := branch.cofinal i hi
    exact ⟨j, hj, ((readBranch j).mp hj).2, later⟩
  have onBranch : Js_cover_copy_rows_d Z ω b Q G Q' G' F :=
    ⟨copy.function, fun i hi => copy.total i (branch.subset i hi), copy.typed,
      fun i j f hi hj => copy.square i j f (branch.subset i hi) (branch.subset j hj)⟩
  obtain_dep ⟨B', P', B, _, _, _, _, _, _, _, _, d, Y, S, _, _, P, j,
    readB', upperCone, incoming, readB, inside, _, _, _, _, _, _, _, source, transitive,
    _, cone, _, _, factor, square⟩ := js_cover_special_copy_actual_limit_l Z tree maps limit branch
      finite readDrop literal upperTree upperMaps hs steps limits selected dropSteps coverage upperLiteral row target onBranch
  obtain_dep ⟨β, U, Qnew, Gnew, DegreeNew, e, added, newTree, newMaps, cover, readU, readQ, readG, readDegree, readId⟩ :=
    js_phalanx_merge_limit_l Z (k := k) tree maps limit branch readB cone
  have lengthEq := Structure.SuccessorOf.eq Z.1 added next
  have live i f (hf : Rd_entry_d i f P) : ∃ v, Rd_entry_d i v P' :=
    (upperCone.domain i).mp (inside i ((cone.domain i).mpr ⟨f, hf⟩))
  obtain_dep ⟨Fnew, newDomain, newCopy, readF⟩ :=
    js_cover_copy_append_limit_rows_l Z tree upperTree upperMaps next copy domain literal upperLiteral readQ readG readId live incoming
      source.1 row target.1 factor square
  have newLiteral i c (ic : Rd_entry_d i c Qnew) : It_mem_d (kp_pair_l (ZF.modelsKP Z)) c := by
    rcases (readQ i c).mp ic with old | ⟨_, code⟩
    · exact literal i c old
    · rw [code]
      exact ⟨Y, S, source, transitive⟩
  refine ⟨b, U, Qnew, Gnew, DegreeNew, e, Fnew, B, P, B', P', d, Y, S, j,
    readBranch, branch, lengthEq ▸ newTree, newMaps, cover, newLiteral, readU, readQ, readG, readDegree, readId,
    readB, inside, cone, readB', upperCone, incoming, (readQ s d).mpr (Or.inr ⟨rfl, rfl⟩),
    source, transitive, factor, square, newDomain, newCopy, readF, ?_⟩
  intro Mark Mark' A' marks copyMarks upperMarks
  have inPrefix i (hi : M.mem i B) : M.mem i s := branch.subset i ((readB i).mp hi).1
  have lowerRows i (hi : M.mem i B) : ∃ c X R, Rd_entry_d i c Q ∧ Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X R := by
    obtain_dep ⟨c, ic⟩ := (tree.model_domain i).mp (inPrefix i hi)
    obtain_dep ⟨X, R, native, _⟩ := literal i c ic
    exact ⟨c, X, R, ic, native.1⟩
  have upperRows i (hi : M.mem i B') : ∃ c X R, Rd_entry_d i c Q' ∧ Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X R := by
    have ib := ((readB' i).mp hi).1
    have iα := upperTree.order.ordinal.transitive s hs i (branch.subset i ib)
    obtain_dep ⟨c, ic⟩ := (upperTree.model_domain i).mp iα
    obtain_dep ⟨X, R, native, _⟩ := upperLiteral i c ic
    exact ⟨c, X, R, ic, native.1⟩
  refine js_cover_copy_replay_limit_predicate_l Z next upperTree.order.ordinal marks copy cone upperCone
    inPrefix inside lowerRows upperRows factor square
    (fun i u x x' hi => copyMarks i u x x' (inPrefix i hi)) ?_
  intro i v x' y' iv xy
  obtain ⟨hi, edge⟩ := (incoming i v).mp iv
  exact upperMarks i v x' y' hi edge xy

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
