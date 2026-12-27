import Conjectures.YesMetaSetTheory.JensenSteelEarlyRootSkolemNamedIsomorphism.CoverEarlyRootSkolemNameIsomorphism

/-! # 已复制的 Skolem 名字子结构中的存在见证

读取目标内部存在指令的实际见证及赋值更新。沿同一双射回读原商值，
保留原支撑及两侧代表，并在更新后的原赋值下读取同一内部矩阵的真值。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 从复制名字子结构的存在行回读带原名字的见证。 -/
theoremₛ js_early_skolem_named_witness_l
    {ω κ ℓ X Y A B L P u₀ u₁ q q' π σ U U' c d R S e E E' n F r o i s f g : M.Domain}
    (src : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c U R) (dst : Smdl_d (kp_pair_l (ZF.modelsKP Z)) d U' S)
    (bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) e U U') (transfer : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d U U' e)
    (rows : ∀ H H', Rd_entry_d H H' e ↔ M.mem H U ∧
      Js_early_skolem_match_d (ZF.modelsKP Z) ω κ ℓ X Y A B L P u₀ u₁ q q' π σ H H')
    (program : Sfm_d (kp_pair_l (ZF.modelsKP Z)) ω n F) (instruction : Rd_entry_d r o F) (existsOp : Sop_d (kp_pair_l (ZF.modelsKP Z)) 3 o i s)
    (hE : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) E ω U) (hE' : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) E' ω U')
    (hf : M.mem f E) (hg : M.mem g E') (assign : Smap_assign_d (kp_pair_l (ZF.modelsKP Z)) ω e f g)
    (truth : Ssat_d (kp_pair_l (ZF.modelsKP Z)) U' S E' F n r g) :
    ∃ x y f' g', M.mem x U ∧ M.mem y U' ∧ Rd_entry_d x y e ∧
      Js_early_skolem_match_d (ZF.modelsKP Z) ω κ ℓ X Y A B L P u₀ u₁ q q' π σ x y ∧
      Senv_update_d (kp_pair_l (ZF.modelsKP Z)) f i x f' ∧ Senv_update_d (kp_pair_l (ZF.modelsKP Z)) g i y g' ∧ Smap_assign_d (kp_pair_l (ZF.modelsKP Z)) ω e f' g' ∧
      Ssat_d (kp_pair_l (ZF.modelsKP Z)) U R E F n s f' ∧ Ssat_d (kp_pair_l (ZF.modelsKP Z)) U' S E' F n s g' := by
  obtain_dep ⟨H, eval⟩ := seval_exists_l (kp_pair_l (ZF.modelsKP Z)) Z U' S E' F program.2.1.1
  obtain_dep ⟨y, g', yU', update', trace'⟩ := (ssat_exists_l (kp_pair_l (ZF.modelsKP Z)) Z program eval instruction existsOp hg).mp truth
  obtain_dep ⟨x, xU, xy⟩ := bij.2 y yU'
  obtain_dep ⟨iω, sr⟩ := (program.2.2 r o instruction).refs_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) existsOp
  have rn := (program.2.1.2.2 r).mpr ⟨o, instruction⟩
  have sn := program.2.1.1.transitive r rn s sr
  obtain_dep ⟨f', update, ff'⟩ := senv_update_exists_l (kp_pair_l (ZF.modelsKP Z)) Z ((hE f).mp hf) iω xU
  have gg' := update'.function_l (kp_pair_l (ZF.modelsKP Z)) ((hE' g).mp hg) iω yU'
  have inputs := assign.update_l (kp_pair_l (ZF.modelsKP Z)) bij.1.1.1 xy update update'
  have trace := (transfer.ssat_l (kp_pair_l (ZF.modelsKP Z)) Z.1 src dst program sn hE hE' ((hE f').mpr ff') ((hE' g').mpr gg') inputs).mpr trace'
  exact ⟨x, y, f', g', xU, yU', xy, ((rows x y).mp xy).2, update, update', inputs, trace, trace'⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
