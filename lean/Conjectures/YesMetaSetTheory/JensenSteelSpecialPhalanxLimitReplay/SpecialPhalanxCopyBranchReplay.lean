import Conjectures.YesMetaSetTheory.JensenSteelSpecialPhalanxLimitReplay.SpecialPhalanxCopyOrder

/-! # 从复制树的实际极限列取原枝

Jensen–Steel 5.16、MSS 3.17。上方策略的极限行已经指定一条共尾枝。
从该行分离严格前驱，并用旧列的同步证明这些指标在原树中仍是共尾枝。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
include Z in
/-- 以同一个上方极限的严格前驱构造原树枝。 -/
theoremₛ js_cover_copy_branch_of_limit_l
    {s α T U : M.Domain} (lower : It_order_d s T) (upper : It_order_d α U)
    (hs : M.mem s α) (limit : M.IsLimitOrdinal s)
    (sync : ∀ i j, M.mem j s → (Rd_entry_d i j T ↔ Rd_entry_d i j U)) :
    ∃ b, It_branch_d s T b ∧
      (∀ i, M.mem i b ↔ M.mem i s ∧ Rd_entry_d i s U) := by
  obtainₛ b, read := ⟪i ∈ s | Rd_entry_d(i, s, U)⟫
  have inside i (hi : M.mem i b) : M.mem i s := ((read i).mp hi).1
  have edge i (hi : M.mem i b) : Rd_entry_d i s U := ((read i).mp hi).2
  refine ⟨b, ⟨inside, ?_, ?_, ?_⟩, read⟩
  · intro i j hi hj
    exact (upper.chain i j s (edge i hi) (edge j hj)).imp
      (fun ij => (sync i j (inside j hj)).mpr ij)
      (fun ji => (sync j i (inside i hi)).mpr ji)
  · intro i j ij hj
    have hi := (lower.bound i j ij).1
    exact (read i).mpr ⟨hi, upper.trans i j s ((sync i j (inside j hj)).mp ij) (edge j hj)⟩
  · intro i hi
    obtain_dep ⟨j, hj, js, later⟩ := upper.cofinal s hs limit i hi
    exact ⟨j, (read j).mpr ⟨hj, js⟩, later⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
