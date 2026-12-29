import Conjectures.YesMetaSetTheory.JensenSteelBackgroundCopyWellfoundedLimit.ArchivedPassiveLimit.CoverEarlyRootExistentialTargetTrace

/-! # Claim 5.23：存在运输的实际商行定位

第 62 轮的目标真值定理要求对存在指令解出的每个见证给出运输三元组。这里
不假定所有满足矩阵的见证都是规范见证，而是先由实际更新赋值恢复规范源值
与规范目标值的配对，再证明：若一个见证带有原规范源图的真实目标复制行，
那么它必等于规范目标商值。源、目标商表上的同一代表原子判定给出这一局部化。

尚缺的一步是为原存在指令解出的任意见证生产这样的复制行；现有有界
Skolem 选择只直接给出源商归属，未给出该目标行。 -/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 从原赋值在同一坐标上的实际条目读回规范源值与规范目标值配对。

这不使用任何“所有满足矩阵的见证均被选中”的前提；源、目标条目已经
由实际赋值图给出，原赋值的一致性随即给出双射图中的实际配对。 -/
theoremₛ js_early_skolem_pair_of_assignment_entries_l
    {ω U U' e f g i sourceValue targetValue : M.Domain}
    (map : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) e U U')
    (sourceFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) f ω U) (targetFn : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) g)
    (assign : Smap_assign_d (kp_pair_l (ZF.modelsKP Z)) ω e f g)
    (sourceEntry : M.PairMember (kp_pair_l (ZF.modelsKP Z)) i sourceValue f)
    (targetEntry : M.PairMember (kp_pair_l (ZF.modelsKP Z)) i targetValue g)
    (hi : M.mem i ω) :
    Rd_entry_d sourceValue targetValue e := by
  obtain_dep ⟨y, _, xy⟩ := map.2.2 sourceValue (sourceFn.output_mem_of_pairMember sourceEntry)
  have iy := assign i hi sourceValue y sourceEntry xy
  have equal := targetFn.2 i y targetValue iy targetEntry
  exact equal ▸ xy

/-- 从实际更新后的赋值读回同一坐标上的规范源值与规范目标值配对。

两张更新方程在坐标 `i` 上分别给出源、目标条目；前一定理再把这两条
实际条目送入更新后赋值的一致性。 -/
theoremₛ js_early_skolem_pair_of_updated_assignment_l
    {ω U U' e f₀ g₀ f₁ g₁ i sourceValue targetValue : M.Domain}
    (map : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) e U U')
    (sourceFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) f₁ ω U) (targetFn : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) g₁)
    (assign : Smap_assign_d (kp_pair_l (ZF.modelsKP Z)) ω e f₁ g₁)
    (sourceUpdate : Senv_update_d (kp_pair_l (ZF.modelsKP Z)) f₀ i sourceValue f₁)
    (targetUpdate : Senv_update_d (kp_pair_l (ZF.modelsKP Z)) g₀ i targetValue g₁)
    (hi : M.mem i ω) :
    Rd_entry_d sourceValue targetValue e := by
  have sourceEntry := (sourceUpdate.2 i sourceValue).mpr (Or.inl ⟨rfl, rfl⟩)
  have targetEntry := (targetUpdate.2 i targetValue).mpr (Or.inl ⟨rfl, rfl⟩)
  exact js_early_skolem_pair_of_assignment_entries_l Z
    map sourceFn targetFn assign sourceEntry targetEntry hi

/-- 指定规范目标值的实际运输三元组。

`copy` 由既有规范匹配与 `js_early_skolem_value_copy_of_representative_l`
产生；本定理只补上第 62 轮 `transported` 还缺的源侧归属和双射配对。源侧
归属从刚恢复的配对沿双射读回。 -/
theoremₛ js_early_skolem_canonical_transport_row_l
    {ω κ ℓ X Y A B L P u₀ u₁ q q' π σ sourceValue targetValue
      U U' e f₀ g₀ i : M.Domain}
    (copy : Js_early_skolem_value_copy_d (ZF.modelsKP Z)
      ω κ ℓ X Y A B L P u₀ u₁ q q' π σ sourceValue targetValue)
    (bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) e U U')
    (sourceFn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) f₀ ω U) (targetFn : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) g₀)
    (assign : Smap_assign_d (kp_pair_l (ZF.modelsKP Z)) ω e f₀ g₀)
    (sourceEntry : M.PairMember (kp_pair_l (ZF.modelsKP Z)) i sourceValue f₀)
    (targetEntry : M.PairMember (kp_pair_l (ZF.modelsKP Z)) i targetValue g₀)
    (hi : M.mem i ω) :
    M.mem sourceValue U ∧ Rd_entry_d sourceValue targetValue e ∧
      Js_early_skolem_value_copy_d (ZF.modelsKP Z)
        ω κ ℓ X Y A B L P u₀ u₁ q q' π σ sourceValue targetValue := by
  have pair := js_early_skolem_pair_of_assignment_entries_l Z
    bij.1.1 sourceFn targetFn assign sourceEntry targetEntry hi
  have sourceMember := bij.1.1.input_mem_of_pairMember pair
  exact ⟨sourceMember, pair, copy⟩

/-- 实际目标复制行把任意见证定位到指定规范目标商值。

行证书包含源图 `f`、它的目标复制 `h`、根复制关系，以及 `h` 对见证 `y`
的实际商代表。规范复制定理先把同一行读成规范目标值的代表；目标商表再
比较这两个同支撑代表，得到 `y = targetValue`。因此运输三元组可在同一
商值上恢复，而不要求预先假定 `y` 是规范见证。 -/
theoremₛ js_early_skolem_transport_of_copy_row_l
    {ω κ K₀ K₁ N T N' T' b b' σ Y S
      ℓ ℓ' F' J' O' Z₀' A₀' p₀' T₀' S₀' q' C' W'
      X A B L P q π u₀ u₁ sourceValue targetValue y
      U U' e n D v v' f h a a' i i' : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K₀ N T)
    (owner' : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K₁ N' T')
    (mn : Smem_d (kp_pair_l (ZF.modelsKP Z)) b N T) (mn' : Smem_d (kp_pair_l (ZF.modelsKP Z)) b' N' T')
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b b' N N' σ)
    (length : Rd_entry_d ℓ ℓ' σ)
    (family' : Em_source_d ω κ ℓ' Y F')
    (system' : Ep_system_d (kp_pair_l (ZF.modelsKP Z)) ω κ ℓ' Y S F' J' O' Z₀' A₀' p₀' T₀' S₀')
    (limit' : Di_limit_d A₀' p₀' T₀' S₀' q' C' W')
    (copy : Js_early_skolem_value_copy_d (ZF.modelsKP Z)
      ω κ ℓ X Y A B L P u₀ u₁ q q' π σ sourceValue targetValue)
    (bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) e U U')
    (targetPair : Rd_entry_d sourceValue targetValue e)
    (hn : M.mem n ω) (fv : Fn0_d n ℓ v)
    (space : Ep_space_d κ n D)
    (aa : Rd_entry_d a a' π) (ii : Rd_entry_d i i' π)
    (vv : Rd_entry_d v v' σ)
    (ff : Js_early_skolem_graph_d (ZF.modelsKP Z) D A X L u₀ a i f)
    (rep : Ep_repr_d q v f sourceValue)
    (hh : Js_early_skolem_graph_d (ZF.modelsKP Z) D B Y P u₁ a' i' h)
    (fh : Js_early_root_rep_d π D Y f h)
    (repY : Ep_repr_d q' v' h y) :
    y = targetValue ∧ M.mem sourceValue U ∧
      Rd_entry_d sourceValue y e ∧
      Js_early_skolem_value_copy_d (ZF.modelsKP Z)
        ω κ ℓ X Y A B L P u₀ u₁ q q' π σ sourceValue y := by
  have targetRep := copy.copies n D v f a i a' i' v' h
    hn fv space ff rep aa ii vv hh fh
  have nn := map.natural_l Z owner.omega owner.transitive owner'.transitive
    mn mn' owner.omega_mem n hn
  have fv' := (map.function_l Z owner.omega owner.transitive owner'.transitive
    mn mn' nn length vv).mp fv
  obtain ⟨V, v'V⟩ := family'.total n v' hn fv'
  have same := ep_repr_atoms_l Z family' system' limit' v'V repY targetRep
  have eq : y = targetValue := same.1.mpr
    (rp_eq_refl_l (family'.at_l Z.1 v'V fv' space).base hh.1)
  subst y
  have sourceMember := bij.1.1.input_mem_of_pairMember targetPair
  exact ⟨rfl, sourceMember, targetPair, copy⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
