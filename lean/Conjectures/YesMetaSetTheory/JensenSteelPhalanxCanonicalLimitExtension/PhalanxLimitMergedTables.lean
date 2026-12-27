import Conjectures.YesMetaSetTheory.JensenSteelPhalanxCanonicalLimitExtension.PhalanxCleanBranch
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.LimitDiagram

/-! # 原 phalanx 表在追加极限后的条件 -/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 原表连同扩展序列满足同一多根表条件。跨根和下降的排除来自允许添入的原枝指标。 -/
theoremₛ js_phalanx_certify_merged_tables_l
    {a s T Q G E Applied Degree N L D b B P β U Q' G' Degree' e : M.Domain}
    (tree : Js_phalanx_tables_d Z a s T Q G E Applied Degree N L D)
    (limit : M.IsLimitOrdinal s) (branch : It_branch_d s T b)
    (readB : ∀ i, M.mem i B ↔ Js_phalanx_limit_index_d a b T D i)
    (domain : M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) B P)
    (next : M.SuccessorOf β s) (order : It_order_d β U)
    (models : M.IsSequenceOfLength (kp_pair_l (ZF.modelsKP Z)) Q' β) (degrees : M.IsSequenceOfLength (kp_pair_l (ZF.modelsKP Z)) Degree' β)
    (function : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) G') (mapOrder : ∀ i j f, It_map_d G' i j f → Rd_entry_d i j U)
    (readU : ∀ i j, Rd_entry_d i j U ↔ Rd_entry_d i j T ∨ j = s ∧ (i = s ∨ M.mem i b))
    (readG : ∀ i j f, It_map_d G' i j f ↔ It_finish_d s G P e i j f) :
    Js_phalanx_tables_d Z a β U Q' G' E Applied Degree' N L D := by
  have no : ¬ M.mem s s := KP.mem_irrefl_d (ZF.modelsKP Z) s
  have oldU i j (hj : M.mem j s) : Rd_entry_d i j U → Rd_entry_d i j T := by
    intro edge
    rcases (readU i j).mp edge with old | ⟨target, _⟩
    · exact old
    · exact (no (target ▸ hj)).elim
  have fromTip r (edge : Rd_entry_d s r U) : r = s := by
    rcases (readU s r).mp edge with old | ⟨target, _⟩
    · exact (no (tree.order.bound s r old).1).elim
    · exact target
  have toTip r (edge : Rd_entry_d r s U) : r = s ∨ M.mem r b := by
    rcases (readU r s).mp edge with old | ⟨_, tip⟩
    · exact (no (tree.order.bound r s old).2).elim
    · exact tip
  have blockedTip : ¬ (M.mem s a ∨ s = a ∨ M.mem s D) := by
    rintro (sa | eq | sd)
    · exact no (limit.1.transitive a tree.last_root s sa)
    · exact no (eq.symm ▸ tree.last_root)
    · exact no (tree.drop_bound s sd).1
  have stop i j f r (hf : It_map_d G' i j f) (ir : Rd_entry_d i r U) (rj : Rd_entry_d r j U)
      (blocked : M.mem r a ∨ r = a ∨ M.mem r D) : r = i := by
    rcases (readG i j f).mp hf with old | ⟨target, diag | leg⟩
    · have hj := (tree.order.bound i j (tree.map_order i j f old)).2
      have rj' := oldU r j hj rj
      have ir' := oldU i r (tree.order.bound r j rj').1 ir
      rcases blocked with ra | eq | drop
      · exact (tree.map_root i j f r old (Or.inl ra) ir' rj').symm
      · exact (tree.map_root i j f r old (Or.inr eq) ir' rj').symm
      · exact tree.map_drop i j f r old drop ir' rj'
    · have atTip : Rd_entry_d s r U := diag.1 ▸ ir
      exact (fromTip r atTip).trans diag.1.symm
    · have atTip : Rd_entry_d r s U := target ▸ rj
      rcases toTip r atTip with eq | hr
      · exact (blockedTip (eq ▸ blocked)).elim
      · by_cases same : r = i
        · exact same
        · have clean := (readB i).mp ((domain i).mpr ⟨f, leg⟩)
          exact (clean.2 r hr (oldU i r (branch.subset r hr) ir) same blocked).elim
  have oldSucc i : (∃ j, M.mem j β ∧ M.SuccessorOf j i) ↔ ∃ j, M.mem j s ∧ M.SuccessorOf j i := by
    constructor
    · rintro ⟨j, hj, step⟩
      rcases (next j).mp hj with hj | same
      · exact ⟨j, hj, step⟩
      · have eq := Z.1.eq_of_same_members j s same
        have stepAtTip : M.SuccessorOf s i := eq ▸ step
        exact (it_successor_not_limit_l Z.1 (limit.1.mem stepAtTip.predecessor_mem) stepAtTip limit).elim
    · rintro ⟨j, hj, step⟩
      exact ⟨j, (next j).mpr (Or.inl hj), step⟩
  refine ⟨order, (next a).mpr (Or.inl tree.last_root), ?_, models.2.1, models.2.2,
    function, mapOrder, ?_, tree.moves, ?_, tree.applied, ?_, degrees.2.1, degrees.2.2,
    tree.nus, ?_, tree.lambdas, ?_, ?_, ?_⟩
  · intro i j hj ij
    exact (readU i j).mpr (Or.inl (tree.root_order i j hj ij))
  · intro i j f r hf blocked ir rj
    exact (stop i j f r hf ir rj (blocked.elim Or.inl (Or.inr ∘ Or.inl))).symm
  · intro i
    exact (tree.move_domain i).trans (and_congr Iff.rfl (oldSucc i).symm)
  · intro j t jt
    obtain ⟨bound, above⟩ := tree.applied_bound j t jt
    exact ⟨(next j).mpr (Or.inl bound), above⟩
  · intro i
    exact (tree.nu_domain i).trans (oldSucc i).symm
  · intro i
    exact (tree.lambda_domain i).trans (oldSucc i).symm
  · intro i hi
    obtain ⟨bound, above⟩ := tree.drop_bound i hi
    exact ⟨(next i).mpr (Or.inl bound), above⟩
  · intro i j f r hf drop ir rj
    exact stop i j f r hf ir rj (Or.inr (Or.inr drop))

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
