import Conjectures.YesMetaSetTheory.JensenSteelMultirootPhalanxLimitTail.PhalanxLimitTail

/-! # 原分支上能进入新极限的指标

CMIP 6.6(4) 与 Jensen–Steel 4.8。有限下降之后的原分支共尾。保留
整个无后续障碍的指标集，因此实际入腿也能从末次下降本身开始。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

set_predicate Js_phalanx_limit_index_d / js_phalanx_limit_index_m (a b T D i) in M :=
  ⟪i ∈ b ∧ ∀ r ∈ b, Rd_entry_d(i, r, T) →
    ¬ esp_eq(r, i) → ¬ (r ∈ a ∨ esp_eq(r, a) ∨ r ∈ D)⟫

/-- 取原枝上实际可以进入新节点的全指标集。用有限下降集的上界证明共尾性，
    并在该集合构造定向关系及对应原箭头。 -/
theoremₛ js_phalanx_clean_branch_l
    {ω a s T Q G E Applied Degree N L D b Δ : M.Domain}
    (tree : Js_phalanx_tables_d Z a s T Q G E Applied Degree N L D)
    (maps : Js_phalanx_actual_maps_d Z ω a T Q G D)
    (limit : M.IsLimitOrdinal s) (branch : It_branch_d s T b)
    (finite : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω Δ) (readDrop : ∀ i, M.mem i Δ ↔ M.mem i b ∧ M.mem i D) :
    ∃ B J, (∀ i, M.mem i B ↔ Js_phalanx_limit_index_d a b T D i) ∧
      Di_order_d B J ∧
      (∀ i j, Rd_entry_d i j J ↔ M.mem i B ∧ M.mem j B ∧ Rd_entry_d i j T) ∧
      (∀ i, M.mem i s → ∃ j, M.mem j B ∧ M.mem i j) ∧
      (∀ i j, Rd_entry_d i j J → ∃ f, It_map_d G i j f) := by
  obtainₛ B, readB' := ⟪i ∈ b | Js_phalanx_limit_index_d(a, b, T, D, i)⟫
  have readB i : M.mem i B ↔ Js_phalanx_limit_index_d a b T D i :=
    (readB' i).trans ⟨And.right, fun h => ⟨h.1, h⟩⟩
  have later {i t j} (hj : M.mem j s) (it : i = t ∨ M.mem i t) (tj : M.mem t j) : M.mem i j :=
    it.elim (fun eq => eq.symm ▸ tj) ((limit.1.mem hj).transitive t tj i)
  have boundTwo i j (hi : M.mem i s) (hj : M.mem j s) :
      ∃ t, M.mem t s ∧ (i = t ∨ M.mem i t) ∧ (j = t ∨ M.mem j t) := by
    rcases limit.1.compare_eq_l Z.1 hi hj with eq | ij | ji
    · exact ⟨j, hj, Or.inl eq, Or.inl rfl⟩
    · exact ⟨j, hj, Or.inr ij, Or.inl rfl⟩
    · exact ⟨i, hi, Or.inl rfl, Or.inr ji⟩
  have above i (hi : M.mem i s) : ∃ j, M.mem j b ∧ M.mem i j := by
    obtain_dep ⟨t, ht, it⟩ := limit.2.2 i hi
    obtain_dep ⟨j, hj, tj⟩ := branch.cofinal t ht
    exact ⟨j, hj, tj.elim (fun eq => eq ▸ it)
      (fun strict => (limit.1.mem (branch.subset j hj)).transitive t strict i it)⟩
  have clean {j : M.Domain} (hj : M.mem j b) (aj : M.mem a j) (late : M.MemberSubset Δ j) :
      M.mem j B := by
    apply (readB j).mpr
    refine ⟨hj, ?_⟩
    intro r hr jr different blocked
    have strict := (tree.order.forward j r jr).resolve_left (fun eq => different eq.symm)
    have hjs := branch.subset j hj
    rcases blocked with ra | eq | drop
    · have ja := (limit.1.mem tree.last_root).transitive r ra j strict
      exact KP.mem_irrefl_d (ZF.modelsKP Z) j ((limit.1.mem hjs).transitive a aj j ja)
    · have ja : M.mem j a := eq ▸ strict
      exact KP.mem_irrefl_d (ZF.modelsKP Z) j ((limit.1.mem hjs).transitive a aj j ja)
    · have rj := late r ((readDrop r).mpr ⟨hr, drop⟩)
      exact KP.mem_irrefl_d (ZF.modelsKP Z) r ((limit.1.mem (branch.subset r hr)).transitive j strict r rj)
  have cofinal i (hi : M.mem i s) : ∃ j, M.mem j B ∧ M.mem i j := by
    obtain_dep ⟨t, ht, it, atRoot⟩ := boundTwo i a hi tree.last_root
    by_cases nonempty : ∃ r, M.mem r Δ
    · have sub : M.MemberSubset Δ s := fun r hr => branch.subset r ((readDrop r).mp hr).1
      obtain_dep ⟨m, hm, greatest⟩ :=
        ZF.finite_max_l (kp_pair_l (ZF.modelsKP Z)) Z maps.omega limit.1 finite sub nonempty
      obtain_dep ⟨u, hu, tu, mu⟩ := boundTwo t m ht (sub m hm)
      obtain_dep ⟨j, hj, uj⟩ := above u hu
      have hjs := branch.subset j hj
      have tj := later hjs tu uj
      have mj := later hjs mu uj
      exact ⟨j, clean hj (later hjs atRoot tj) (fun r hr =>
        later hjs ((greatest r hr).elim Or.inr Or.inl) mj), later hjs it tj⟩
    · obtain_dep ⟨j, hj, tj⟩ := above t ht
      have hjs := branch.subset j hj
      exact ⟨j, clean hj (later hjs atRoot tj) (fun r hr => (nonempty ⟨r, hr⟩).elim),
        later hjs it tj⟩
  obtainₛ J, _relation, readJ := ⟪i, j ∈ B | Rd_entry_d(i, j, T)⟫ using (kp_pair_l (ZF.modelsKP Z))
  have refl i (hi : M.mem i B) : Rd_entry_d i i J :=
    (readJ i i).mpr ⟨hi, hi, tree.order.refl i (branch.subset i ((readB i).mp hi).1)⟩
  have directed : Di_order_d B J := by
    refine ⟨refl, ?_, ?_, ?_⟩
    · intro i j k ij jk
      obtain ⟨hi, _, oldIJ⟩ := (readJ i j).mp ij
      obtain ⟨_, hk, oldJK⟩ := (readJ j k).mp jk
      exact (readJ i k).mpr ⟨hi, hk, tree.order.trans i j k oldIJ oldJK⟩
    · intro i j ij
      exact ⟨((readJ i j).mp ij).1, ((readJ i j).mp ij).2.1⟩
    · intro i j hi hj
      rcases branch.chain i j ((readB i).mp hi).1 ((readB j).mp hj).1 with ij | ji
      · exact ⟨j, hj, (readJ i j).mpr ⟨hi, hj, ij⟩, refl j hj⟩
      · exact ⟨i, hi, refl i hi, (readJ j i).mpr ⟨hj, hi, ji⟩⟩
  refine ⟨B, J, readB, directed, readJ, cofinal, ?_⟩
  intro i j ij
  obtain ⟨hi, hj, edge⟩ := (readJ i j).mp ij
  apply maps.available i j edge
  intro r ir rj different
  exact ((readB i).mp hi).2 r (branch.down r j rj ((readB j).mp hj).1) ir different

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
