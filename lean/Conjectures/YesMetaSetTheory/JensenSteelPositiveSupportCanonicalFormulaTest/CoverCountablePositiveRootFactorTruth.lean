import Conjectures.YesMetaSetTheory.JensenSteelRightRootUltrapowerTruth.CoverCountableRootFactorTruth
import Conjectures.YesMetaSetTheory.JensenSteelPositiveSupportCanonicalFormulaTest.CoverPositiveDegreeAppliedTest
import YesMetaZFC.Model.SetTheory.Types.CanonicalSatisfaction

/-! # 正度右根因子：可验收分支与主码缺口

本文件证明两个彼此衔接但层级不同的结论。第一，实际完整超幂因子给出的右根
可限制到任何包含全部规范码集的公式码集合。第二，正度施加测试中的实际支撑
真值集可逐点解码为规范内部公式码、实际赋值与原来的 Σ₁ 公式真值。

第二结论不把自然因子提升为下一度初等嵌入。它准确给出后续交换消去所需的
主码见证；自然因子对这些码的保存仍须由原鼠的正度 Skolem 语义证明。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 完整内部初等图限制到包含全部规范码集的集合。 -/
theoremₛ smap_code_set_of_full_l
    {ω c d X Y j A : M.Domain}
    (h : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d X Y j)
    (hA : ∀ C, Scode_d (kp_pair_l (ZF.modelsKP Z)) ω C → M.MemberSubset A C) :
    Smap_code_set_d Z ω c d X Y j A := by
  obtain_dep ⟨hj, C, hC, sat⟩ := h
  exact ⟨hj, fun a ha f g hf hg hfg => sat a f g (hA C hC a ha) hf hg hfg⟩

/-- 实际完整超幂因子给出的右根码集保存；不假定因子或右根的码集真值等价。 -/
theoremₛ js_cover_countable_right_root_ultrapower_code_set_l
    {ω c d e X Y R W S j k ψ κ L F A : M.Domain}
    (right : Fn0_d X Y j)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y R) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) e W S)
    (ultra : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω κ L F d e k)
    (collapse : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c e X W ψ)
    (codes : ∀ C, Scode_d (kp_pair_l (ZF.modelsKP Z)) ω C → M.MemberSubset A C)
    (square : ∀ x y z, Rd_entry_d x y j → Rd_entry_d y z k → Rd_entry_d x z ψ) :
    Smap_code_set_d Z ω c d X Y j A := by
  have full := js_cover_countable_right_root_ultrapower_full_l Z right source target ultra collapse square
  exact smap_code_set_of_full_l Z full codes

/-- 沿右根、实际因子和塌缩逆图的交换方块运输同一组赋值。 -/
theoremₛ js_root_factor_assign_l
    {ω X Y W j k ψ : M.Domain}
    (right : Fn0_d X Y j)
    (_factor : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) k Y W)
    (root : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) ψ X W)
    (square : ∀ x y z, Rd_entry_d x y j → Rd_entry_d y z k → Rd_entry_d x z ψ)
    {f g : M.Domain}
    (hf : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) f ω X)
    (hg : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) g ω Y)
    (hfg : Smap_assign_d (kp_pair_l (ZF.modelsKP Z)) ω j f g) :
    ∃ h, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) h ω W ∧
      Smap_assign_d (kp_pair_l (ZF.modelsKP Z)) ω ψ f h ∧ Smap_assign_d (kp_pair_l (ZF.modelsKP Z)) ω k g h := by
  have rightFn := fn0_function_l (ZF.modelsKP Z) right
  obtain_dep ⟨h, hh, hfl⟩ := smap_assign_exists_l (kp_pair_l (ZF.modelsKP Z)) Z root.1 hf
  have hhk : Smap_assign_d (kp_pair_l (ZF.modelsKP Z)) ω k g h := by
    intro i hi x y hgx hky
    obtain_dep ⟨u, hu, hiu⟩ := hf.2.2 i hi
    obtain_dep ⟨v, _, huv⟩ := rightFn.2.2 u hu
    have hgv := hfg i hi u v hiu huv
    have same := hg.1.2 i v x hgv hgx
    exact hfl i hi u y hiu (square u x y (same ▸ huv) hky)
  exact ⟨h, hh, hfl, hhk⟩

/-- 实际完整超幂分支的赋值运输，供下一度主码证明直接消费。 -/
theoremₛ js_cover_countable_right_root_ultrapower_assign_l
    {ω c d e X Y R W S j k ψ κ L F : M.Domain}
    (right : Fn0_d X Y j)
    (source : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y R) (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) e W S)
    (ultra : It_ultra_d (kp_pair_l (ZF.modelsKP Z)) ω κ L F d e k)
    (collapse : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c e X W ψ)
    (square : ∀ x y z, Rd_entry_d x y j → Rd_entry_d y z k → Rd_entry_d x z ψ)
    {f g : M.Domain}
    (hf : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) f ω X)
    (hg : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) g ω Y)
    (hfg : Smap_assign_d (kp_pair_l (ZF.modelsKP Z)) ω j f g) :
    ∃ h, M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) h ω W ∧
      Smap_assign_d (kp_pair_l (ZF.modelsKP Z)) ω ψ f h ∧ Smap_assign_d (kp_pair_l (ZF.modelsKP Z)) ω k g h := by
  have factor := ultra.elementary_l Z source.1 target.1
  exact js_root_factor_assign_l Z right factor.1 collapse.1 square hf hg hfg

/-- 将正度支撑公式的实际读法解码为规范内部主码和实际赋值。 -/
theoremₛ positive_support_read_nat_code_l
    {ω c C A R D T : M.Domain}
    (hw : M.IsOmega ω)
    (pred : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C A R)
    (value : ∀ x, M.mem x D → M.mem x C)
    {m : Nat} {φ : Formula 1 (m + 1)}
    (_hφ : Pr_sigma1_d φ) (cφ : φ.FreeClosed)
    (η : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) pred.1.2.1) m)
    (read : ∀ x, M.mem x T ↔ ∃ hx : M.mem x D,
      Formula.satisfies (η.push ⟨x, value x hx⟩) φ) :
    ∀ x, M.mem x T ↔ ∃ (hx : M.mem x D) (a z E f : M.Domain),
      M.mem z ω ∧ Sc_num_d (kp_pair_l (ZF.modelsKP Z)) ω a z ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) f ω C ∧ M.mem f E ∧
      M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) E ω C ∧ Satisfies_d (kp_pair_l (ZF.modelsKP Z)) ω c a f ∧
      Formula.satisfies (η.push ⟨x, value x hx⟩) φ := by
  intro x
  constructor
  · intro hxT
    obtain_dep ⟨hxD, truth⟩ := (read x).mp hxT
    obtain_dep ⟨z, E, f, hz, hE, hf, sat⟩ :=
      source_nat_satisfaction_l (kp_pair_l (ZF.modelsKP Z)) Z hw pred.1 φ cφ (η.push ⟨x, value x hxD⟩)
    obtain_dep ⟨a, ha, code⟩ := sat.mpr truth
    exact ⟨hxD, a, z, E, f, hz, ha, (hE f).mp hf, hf, hE, code, truth⟩
  · rintro ⟨hxD, a, z, E, f, hz, ha, hf, hfE, hE, code, truth⟩
    exact (read x).mpr ⟨hxD, truth⟩

/-- 正度施加测试的编码加强：原结论之外，每个真值点都有实际内部主码见证。 -/
theoremₛ js_cover_positive_degree_applied_nat_test_l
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
    {m : Nat} {φ : Formula 1 (m + 1)} (hφ : Pr_sigma1_d φ) (cφ : φ.FreeClosed)
    (η : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := B) pred.1.2.1) m)
    (η' : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := B') pred'.1.2.1) m)
    (parameters : ∀ j, Rd_entry_d (η.bound j).val (η'.bound j).val π) :
    ∃ dC' : M.MemberSubset D C', ∃ a' U U' T,
      Rd_entry_d a a' σ ∧ Ei_d ω L' a' ∧ Rd_entry_d a U F ∧ Rd_entry_d a' U' F' ∧
      M.mem T Y ∧ M.mem T C ∧ M.mem T C' ∧ M.MemberSubset T D ∧ Rd_entry_d T T σ ∧
      (M.mem T U ↔ M.mem T U') ∧ (∀ x, M.mem x T → Rd_entry_d x x π) ∧
      (∀ x, M.mem x T ↔ ∃ hx : M.mem x D,
        Formula.satisfies (η'.push ⟨x, dC' x hx⟩) φ) ∧
      (∀ x, M.mem x T ↔ ∃ (hx : M.mem x D) (code z E f : M.Domain),
        M.mem z ω ∧ Sc_num_d (kp_pair_l (ZF.modelsKP Z)) ω code z ∧ M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) f ω C' ∧ M.mem f E ∧
        M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) E ω C' ∧ Satisfies_d (kp_pair_l (ZF.modelsKP Z)) ω H' code f ∧
        Formula.satisfies (η'.push ⟨x, dC' x hx⟩) φ) := by
  obtain_dep ⟨dC', a', U, U', T, aa', support', aU, aU', tY, tC, tC', sub, tt, measure,
      fixed, read⟩ :=
    js_cover_positive_degree_applied_test_l Z source target mc mc' root critical pred pred' lift oa
      level stage closed projectum pC generated κρ lim owner owner' mo mo' map κfixed low length
      extender agree agree' family family' nw space support supportFn hφ cφ η η' parameters
  have coded := positive_support_read_nat_code_l Z source.omega pred' dC' hφ cφ η' read
  exact ⟨dC', a', U, U', T, aa', support', aU, aU', tY, tC, tC', sub, tt, measure, fixed,
    read, coded⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
