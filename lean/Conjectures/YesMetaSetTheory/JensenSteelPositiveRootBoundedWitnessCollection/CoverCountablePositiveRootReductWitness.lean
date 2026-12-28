import Conjectures.YesMetaSetTheory.JensenSteelPositiveSupportCanonicalFormulaTest.CoverCountablePositiveRootFactorTruth

/-! # 正度 reduct 分支的实际存在见证运输

本文件把正度施加测试中的测度一真值集加强为实际存在见证的运输。源见证先从
目标真值沿 Σ₁ 自然因子反射取出，再逐点送到目标层；目标矩阵公式在该见证下
取得规范自然数码、实际赋值和主码满足证书。这里只使用自然因子的 Σ₁ 初等性，
不把它提升为全初等嵌入，也不假设下一度真值等价。

公式范围明确限定为一个前导存在量词 ``∃w, ψ``，其中 ``ψ`` 本身是 Σ₁ 公式。
对更长的存在量词前缀，本文件不宣称已返回全部内部见证。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 沿 Σ₁ 自然因子搬运一个实际存在见证，并在目标层取得该矩阵见证的主码证书。 -/
theoremₛ spred_s1map_exists_witness_nat_l
    {ω c X R d Y S j : M.Domain}
    (hω : M.IsOmega ω)
    (source : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X R) (target : Smdl_d (kp_pair_l (ZF.modelsKP Z)) d Y S)
    (lift : Spred_s1map_d (kp_pair_l (ZF.modelsKP Z)) c R d S j source target)
    {m : Nat} {ψ : Formula 1 (m + 2)}
    (hψ : Pr_sigma1_d ψ) (cψ : ψ.FreeClosed)
    (η : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) source.2.1) m)
    (η' : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := S) target.2.1) m)
    (parameters : ∀ i, Rd_entry_d (η.bound i).val (η'.bound i).val j)
    (x : M.Domain) (hx : M.mem x X) (hx' : M.mem x Y)
    (hxfix : Rd_entry_d x x j)
    (w : M.Domain) (hwX : M.mem w X)
    (sourceTruth : Formula.satisfies ((η.push ⟨x, hx⟩).push ⟨w, hwX⟩) ψ) :
    ∃ (w' : M.Domain) (hw' : M.mem w' Y) (a z E f : M.Domain),
      Rd_entry_d w w' j ∧
      Formula.satisfies ((η'.push ⟨x, hx'⟩).push ⟨w', hw'⟩) ψ ∧
      M.mem z ω ∧ Sc_num_d (kp_pair_l (ZF.modelsKP Z)) ω a z ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) f ω Y ∧
      M.mem f E ∧ M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) E ω Y ∧ Satisfies_d (kp_pair_l (ZF.modelsKP Z)) ω d a f := by
  obtain_dep ⟨w', hw', hww'⟩ := lift.inject.1.2.2 w hwX
  have targetTruth : Formula.satisfies ((η'.push ⟨x, hx'⟩).push ⟨w', hw'⟩) ψ :=
    (lift.s0_l (kp_pair_l (ZF.modelsKP Z))).sigma1_forward_l (kp_pair_l (ZF.modelsKP Z)) hψ cψ
      ((η.push ⟨x, hx⟩).push ⟨w, hwX⟩)
      ((η'.push ⟨x, hx'⟩).push ⟨w', hw'⟩)
      (Fin.cases hww' (Fin.cases hxfix parameters)) sourceTruth
  obtain_dep ⟨z, E, f, hz, hE, hf, sat⟩ :=
    source_nat_satisfaction_l (kp_pair_l (ZF.modelsKP Z)) Z hω target ψ cψ
      ((η'.push ⟨x, hx'⟩).push ⟨w', hw'⟩)
  obtain_dep ⟨a, ha, code⟩ := sat.mpr targetTruth
  exact ⟨w', hw', a, z, E, f, hww', targetTruth, hz, ha,
    (hE f).mp hf, hf, hE, code⟩

/-- 正度施加测试的 reduct 加强：同一支撑证书下，每个真值点都有可运输的实际
    存在见证，且目标矩阵见证带有规范主码满足证书。 -/
theoremₛ js_cover_positive_degree_reduct_witness_l
    {ω κ κ' K₀ K₁ KO KO' C C' R R' c c' π A B A' B' H H' ρ p Y Q d S α β
      O O' V V' b b' σ L L' F F' n D a : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K₀ C R) (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K₁ C' R')
    (mc : Smem_d (kp_pair_l (ZF.modelsKP Z)) c C R) (mc' : Smem_d (kp_pair_l (ZF.modelsKP Z)) c' C' R')
    (root : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c c' C C' π) (critical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) C π κ κ')
    (pred : Spred_d (kp_pair_l (ZF.modelsKP Z)) H C A B) (pred' : Spred_d (kp_pair_l (ZF.modelsKP Z)) H' C' A' B')
    (lift : Spred_s1map_d (kp_pair_l (ZF.modelsKP Z)) H B H' B' π pred.1 pred'.1)
    (oa : M.IsOrdinal α) (level : Ja_value_d A α C)
    (stage : Ra_r1_d (ZF.modelsKP Z) ω A α H C ρ p β Y Q d S)
    (closed : Ra_closed_d Q Y) (projectum : Ra_pr1_d (ZF.modelsKP Z) ω H C ρ)
    (pC : M.mem p C) (generated : Ra_r1_gen_d (ZF.modelsKP Z) ω H C ρ p)
    (κρ : M.mem κ ρ) (lim : M.IsLimitOrdinal κ)
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ KO O V) (owner' : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ KO' O' V')
    (mo : Smem_d (kp_pair_l (ZF.modelsKP Z)) b O V) (mo' : Smem_d (kp_pair_l (ZF.modelsKP Z)) b' O' V')
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω b b' O O' σ) (κfixed : Rd_entry_d κ κ σ)
    (low : ∀ x, M.mem x κ → Rd_entry_d x x σ)
    (length : Rd_entry_d L L' σ) (extender : Rd_entry_d F F' σ)
    (agree : Ea_agree_d ω κ C O) (agree' : Ea_agree_d ω κ C' O')
    (family : Em_source_d ω κ L O F) (family' : Em_source_d ω κ L' O' F')
    (nw : M.mem n ω) (space : Ep_space_d κ n D) (support : Ei_d ω L a)
    (supportFn : Fn0_d n L a)
    {m : Nat} {ψ : Formula 1 (m + 2)}
    (hψ : Pr_sigma1_d ψ) (cψ : ψ.FreeClosed)
    (cφ : (Definitional.Formula.existsE ψ).FreeClosed)
    (η : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := B) pred.1.2.1) m)
    (η' : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := B') pred'.1.2.1) m)
    (parameters : ∀ j, Rd_entry_d (η.bound j).val (η'.bound j).val π) :
    ∃ dC' : M.MemberSubset D C', ∃ a' U U' T,
      Rd_entry_d a a' σ ∧ Ei_d ω L' a' ∧ Rd_entry_d a U F ∧ Rd_entry_d a' U' F' ∧
      M.mem T Y ∧ M.mem T C ∧ M.mem T C' ∧ M.MemberSubset T D ∧ Rd_entry_d T T σ ∧
      (M.mem T U ↔ M.mem T U') ∧ (∀ x, M.mem x T → Rd_entry_d x x π) ∧
      (∀ x, M.mem x T ↔ ∃ hx : M.mem x D,
        Formula.satisfies (η'.push ⟨x, dC' x hx⟩) (.existsE ψ)) ∧
      ∀ x, M.mem x T →
        ∃ (hx : M.mem x D) (hxY : M.mem x Y) (hxC : M.mem x C)
          (w : M.Domain) (hw : M.mem w C)
          (w' : M.Domain) (hw' : M.mem w' C')
          (code z E f : M.Domain),
          Rd_entry_d w w' π ∧
          Formula.satisfies ((η.push ⟨x, stage.initial x hxY⟩).push ⟨w, hw⟩) ψ ∧
          Formula.satisfies ((η'.push ⟨x, dC' x hx⟩).push ⟨w', hw'⟩) ψ ∧
          M.mem z ω ∧ Sc_num_d (kp_pair_l (ZF.modelsKP Z)) ω code z ∧
          M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) f ω C' ∧ M.mem f E ∧
          M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) E ω C' ∧ Satisfies_d (kp_pair_l (ZF.modelsKP Z)) ω H' code f := by
  obtain_dep ⟨dC', a', U, U', T, aa', support', aU, aU', tY, tC, tC', sub, tt,
      measure, fixed, read, _⟩ :=
    js_cover_positive_degree_applied_nat_test_l Z source target mc mc' root critical pred pred' lift
      oa level stage closed projectum pC generated κρ lim owner owner' mo mo' map κfixed low
      length extender agree agree' family family' nw space support supportFn (.existsE hψ) cφ
      η η' parameters
  refine ⟨dC', a', U, U', T, aa', support', aU, aU', tY, tC, tC', sub, tt,
    measure, fixed, read, ?_⟩
  intro x hxT
  obtain ⟨hxD, targetTruth⟩ := (read x).mp hxT
  have trY := ja_value_trans_l (ZF.models_kpi_l Z) stage.level
  have hxY : M.mem x Y := trY T tY x hxT
  have hxC : M.mem x C := stage.initial x hxY
  have sourceTruth : Formula.satisfies (η.push ⟨x, stage.initial x hxY⟩) (.existsE ψ) :=
    (lift.source (.existsE ψ) cφ (.existsE hψ)
      (η.push ⟨x, stage.initial x hxY⟩) (η'.push ⟨x, dC' x hxD⟩)
      (Fin.cases (fixed x hxT) parameters)).mpr targetTruth
  obtain_dep ⟨w, sourceMatrix⟩ := (Formula.satisfies_exists_iff ..).mp sourceTruth
  obtain_dep ⟨w', hw', code, z, E, f, hww', targetMatrix, hz, hnum, hfC', hfE, hE, hsat⟩ :=
    spred_s1map_exists_witness_nat_l Z source.omega pred.1 pred'.1 lift hψ cψ
      η η' parameters x (stage.initial x hxY) (dC' x hxD) (fixed x hxT)
      w.val w.property sourceMatrix
  exact ⟨hxD, hxY, hxC, w.val, w.property, w', hw', code, z, E, f,
    hww', sourceMatrix, targetMatrix, hz, hnum, hfC', hfE, hE, hsat⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
