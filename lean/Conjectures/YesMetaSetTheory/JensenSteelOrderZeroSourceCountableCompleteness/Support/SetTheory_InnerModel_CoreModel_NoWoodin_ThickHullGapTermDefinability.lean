import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroSourceCountableCompleteness.Support.SetTheory_InnerModel_CoreModel_NoWoodin_ThickHullGapSkolemWitness
import YesMetaZFC.Model.SetTheory.Reflection.SkolemSyntax

/-! # 4.31 Mitchell 见证的真实选择规则与有界公式码

原有限元标准形中的每一行都是原运算图的实际行。把该行限制到原司寇伦
选择图后，`Ssk_d.select` 给出真实选择规则；有界关系集由这条规则和原来
两端之间的见证实际分离得到。公式码消费者只使用该集合的原子成员公式，
不假设原运算图属于旧壳，也不假设目标关系或旧壳见证已经成立。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal

universe u
variable {M : Structure.{u}} (V : M.Models ZFC)

set_predicate_rule gap_rule_choice := ssk_choice_sat_l

section
variable (Jp : kpair_convention_l.Interpretation M)

/-- 原有限元项标准形中的实际输入行和实际输出行。 -/
set_predicate Js_gap_term_row_d / js_gap_term_row_m
    (ω T K term e d y p) in M using Jp :=
  ⟪∃ n P s zero, n ∈ ω ∧ Formula.satisfies_isFunctionFromTo_iff(s, n, P) ∧
    (∀ x, x ∉ zero) ∧
    (∀ i x, rd_entry0_sat_l(i, x, s) ↔
      Formula.satisfies_extensionalEq_iff_eq(i, zero) ∧
      Formula.satisfies_extensionalEq_iff_eq(x, e) ∨
      ∃ j, KP.succ0_sat_l(i, j) ∧ rd_entry0_sat_l(j, x, d)) ∧
    term ∈ T ∧ kpair0_sat_l(p, term, s) ∧ rd_entry0_sat_l(p, y, K)⟫

/-- 单个真实司寇伦选择规则所表达的两端之间有界关系。 -/
set_predicate Js_gap_single_rule_relation_d / js_gap_single_rule_relation_m
    (ω source X u K₀ T term d lower upper x) in M using Jp :=
  ⟪x ∈ lower ∧ ∃ y ∈ upper, ∃ p,
    Js_gap_term_row_d(ω, T, K₀, term, x, d, y, p) ∧
    lower ∈ y ∧ gap_rule_choice(ω, source, X, u, p, y)⟫
end

/-- 原项值标准形与显式输入行的等价。 -/
theoremₛ js_gap_term_value_iff_row_l
    {ω T K term e d y : M.Domain} :
    Js_gap_term_value_d V ω T K term e d y ↔
      ∃ p, Js_gap_term_row_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω T K term e d y p := by
  constructor
  · rintro ⟨n, P, s, p, zero, hn, hs, hzero, hread, hterm, hpair, hrow⟩
    exact ⟨p, n, P, s, zero, hn, hs, hzero, hread, hterm, hpair, hrow⟩
  · rintro ⟨p, n, P, s, zero, hn, hs, hzero, hread, hterm, hpair, hrow⟩
    exact ⟨n, P, s, p, zero, hn, hs, hzero, hread, hterm, hpair, hrow⟩

/-- 显式输入行上的原运算图输出。 -/
theoremₛ js_gap_term_row_output_l
    {ω T K term e d y p : M.Domain}
    (row : Js_gap_term_row_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω T K term e d y p) : Rd_entry_d p y K := by
  obtain_dep ⟨n, P, s, zero, hn, hs, hzero, hread, hterm, hpair, hrow⟩ := row
  exact hrow

/-- 原选择图上的真实行自动满足单个选择规则；因此有界关系与原见证公式同义。 -/
theoremₛ js_gap_single_rule_relation_iff_l
    {ω source X u C S T₀ D₀ K₀ T term d lower upper x : M.Domain}
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X u C S T₀ D₀ K₀) :
    Js_gap_single_rule_relation_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X u K₀ T term d lower upper x ↔
      Js_gap_skolem_relation_d V ω T K₀ term d lower upper x := by
  constructor
  · rintro ⟨hx, y, hupper, p, row, hlower, hchoice⟩
    exact ⟨hx, y, (js_gap_term_value_iff_row_l V).mpr ⟨p, row⟩, hlower, hupper⟩
  · rintro ⟨hx, y, hvalue, hlower, hupper⟩
    obtain_dep ⟨p, row⟩ := (js_gap_term_value_iff_row_l V).mp hvalue
    exact ⟨hx, y, hupper, p, row, hlower,
      skolem.select p y (js_gap_term_row_output_l V row)⟩

private theoremₛ js_gap_single_rule_separates_l
    {ω source X u K₀ T term d lower upper : M.Domain} :
    ∃ A, ∀ x, M.mem x A ↔
      Js_gap_single_rule_relation_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X u K₀ T term d lower upper x := by
  obtainₛ A, hA := ⟪x ∈ lower |
    Js_gap_single_rule_relation_d(ω, source, X, u, K₀, T, term, d, lower, upper, x)⟫ using (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V)))
  refine ⟨A, fun x => (hA x).trans ?_⟩
  exact ⟨And.right, fun h => ⟨h.1, h⟩⟩

/-- 由真实选择规则实际分离出的有界关系集。 -/
noncomputable def Js_gap_single_rule_bounded_set
    (ω source X u K₀ T term d lower upper : M.Domain) : M.Domain :=
  Classical.choose (js_gap_single_rule_separates_l V
    (ω := ω) (source := source) (X := X) (u := u)
    (K₀ := K₀) (T := T) (term := term) (d := d)
    (lower := lower) (upper := upper))

/-- 有界关系集的逐点读法由分离公理直接给出。 -/
theoremₛ js_gap_single_rule_bounded_set_read_l
    {ω source X u K₀ T term d lower upper : M.Domain} :
    ∀ x, M.mem x (Js_gap_single_rule_bounded_set V
      ω source X u K₀ T term d lower upper) ↔
      Js_gap_single_rule_relation_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X u K₀ T term d lower upper x := by
  intro x
  exact Classical.choose_spec (js_gap_single_rule_separates_l V
    (ω := ω) (source := source) (X := X) (u := u)
    (K₀ := K₀) (T := T) (term := term) (d := d)
    (lower := lower) (upper := upper)) x

/-- 在指定新鲜坐标上表达一个有界集合之成员关系的原子公式码。 -/
def Js_gap_member_formula_code_d
    (I : kpair_convention_l.Interpretation M)
    (ω source X C A index : M.Domain) : Prop :=
  ∃ formula, M.mem formula C ∧
    ∀ f, M.IsSetFunctionFromTo I f ω X →
      ∀ x g, M.mem x X → Senv_update_d I f index x g →
        (Satisfies_d I ω source formula g ↔ M.mem x A)

/-- 真实选择规则的有界关系集给出原 Mitchell 公式码证书。

唯一保留的编码接口是新鲜坐标上的原子成员公式码；原关系、原项值和原
司寇伦选择行的正确性均在当前文件内证明。
-/
theoremₛ js_gap_skolem_formula_code_single_rule_l
    {ω source X u C S T₀ D₀ K₀ T term P d lower upper J : M.Domain}
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X u C S T₀ D₀ K₀)
    (hullSubset : M.MemberSubset J X)
    (memberCode : ∀ index, M.mem index ω →
      Js_gap_member_formula_code_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X C
        (Js_gap_single_rule_bounded_set V
          ω source X u K₀ T term d lower upper) index) :
    Js_gap_skolem_formula_code_d V (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X C J T K₀ term P d lower upper := by
  intro n hn params s bound index layout indexFresh indexω
  obtain_dep ⟨formula, hFormula, denotes⟩ := memberCode index indexω
  refine ⟨formula, hFormula, ?_⟩
  intro f agree hf x g hx hg
  exact (denotes f (hf.mono_target_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) hullSubset) x g hx hg).trans
    ((js_gap_single_rule_bounded_set_read_l V
      (ω := ω) (source := source) (X := X) (u := u)
      (K₀ := K₀) (T := T) (term := term) (d := d)
      (lower := lower) (upper := upper) x).trans
      (js_gap_single_rule_relation_iff_l V skolem))

/-- 原 TV 见证消费者直接使用真实选择规则构造的公式码。

本定理不接收公式码正确性、旧壳存在见证、原运算图属于旧壳或种子递减等
额外前提；它只把新鲜坐标的原子成员编码保留为显式接口。
-/
theoremₛ js_gap_skolem_witness_of_tv_single_rule_l
    {ω Ω source X u C S T₀ D₀ K₀ T ν A c d term lower upper J : M.Domain}
    (hω : M.IsOmega ω) (hΩ : M.IsOrdinal Ω)
    (ΩX : M.MemberSubset Ω X) (νΩ : M.mem ν Ω)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X u C S T₀ D₀ K₀)
    (tv : Stv_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X C J)
    (memberCode : ∀ index, M.mem index ω →
      Js_gap_member_formula_code_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω source X C
        (Js_gap_single_rule_bounded_set V
          ω source X u K₀ T term d lower upper) index)
    (hullSubset : M.MemberSubset J X)
    (hcν : M.mem c ν) (finite : ∃ n, M.mem n ω ∧ Fn0_d n A d)
    (termAt : Js_gap_term_value_d V ω T K₀ term c d ν)
    (hLowerν : M.mem lower ν) (hcLower : M.mem c lower) (hνUpper : M.mem ν upper)
    (hLowerJ : M.mem lower J) (hUpperJ : M.mem upper J)
    (paramsJ : ∀ i x, Rd_entry_d i x d → M.mem x J) :
    ∃ e y, M.mem e J ∧ M.mem e lower ∧ M.mem lower y ∧ M.mem y upper ∧
      Js_gap_term_value_d V ω T K₀ term e d y := by
  have certificate := js_gap_skolem_formula_code_single_rule_l V (P := A)
    skolem hullSubset memberCode
  exact js_gap_skolem_witness_of_tv_l V hω hΩ ΩX νΩ tv certificate hullSubset
    hcν finite termAt hLowerν hcLower hνUpper hLowerJ hUpperJ paramsJ

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
