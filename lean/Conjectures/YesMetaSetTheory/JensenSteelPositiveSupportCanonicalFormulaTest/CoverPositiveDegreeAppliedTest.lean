import Conjectures.YesMetaSetTheory.JensenSteelPositiveSupportCanonicalFormulaTest.CoverPositiveDegreeMeasure
import Conjectures.YesMetaSetTheory.JensenSteelCoverCountableSavedActiveRow.CoverPositiveDegreeFixedSpace

/-! # 正度真值集的两侧归属与施加腿固定性

Jensen–Steel 5.16，MSS 3.17。`js_cover_positive_degree_copy_test_l` 给出正度查询的真值集在
施加模型与所属腿测度行上的一致判定。这里把它整理成下游可直接消费的形式：真值集同时属于两个
施加模型，是原有限 κ 幂的子集，其每个点都被施加腿的根映射固定；并且若所属腿的测度行判该
真值集为正度，则施加侧测度行同样判为正度，且原 Σ₁ 公式在该集合上成立。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 正度真值集的两侧归属：真值集属于两个施加模型，是原有限 κ 幂的子集，
    其每个点被施加腿的根映射固定，所属腿的测度判定在两侧一致。 -/
theoremₛ js_cover_positive_degree_applied_test_l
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
      ∀ x, M.mem x T ↔ ∃ hx : M.mem x D, Formula.satisfies (η'.push ⟨x, dC' x hx⟩) φ := by
  obtain_dep ⟨dC', a', U, U', T, aa', support', aU, aU', tY, tC', tt, measure, read⟩ :=
    js_cover_positive_degree_copy_test_l Z source target mc mc' root critical pred pred' lift oa
      level stage closed projectum pC generated κρ lim owner owner' mo mo' map κfixed low length
      extender agree agree' family family' nw space support supportFn hφ cφ η η' parameters
  have sub : M.MemberSubset T D := by
    intro x hx
    obtain ⟨hxD, _⟩ := (read x).mp hx
    exact hxD
  have fixed := js_cover_positive_degree_space_fixed_l Z source target mc mc' root critical nw
    space
  refine ⟨dC', a', U, U', T, aa', support', aU, aU', tY, stage.initial T tY, tC', sub, tt, measure,
    fun x hx => fixed x (sub x hx), read⟩

/-- 正度分支的施加侧结论：若所属腿的测度行判真值集为正度，则施加侧测度行同样判为正度，
    且该真值集属于两个施加模型并在其上满足原 Σ₁ 公式。 -/
theoremₛ js_cover_positive_degree_applied_measure_one_l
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
      Rd_entry_d a a' σ ∧ Rd_entry_d a U F ∧ Rd_entry_d a' U' F' ∧
      M.mem T Y ∧ M.mem T C ∧ M.mem T C' ∧ Rd_entry_d T T σ ∧
      (M.mem T U → M.mem T U' ∧ ∀ x, M.mem x T →
        ∃ hx : M.mem x D, Formula.satisfies (η'.push ⟨x, dC' x hx⟩) φ) := by
  obtain_dep ⟨dC', a', U, U', T, aa', _, aU, aU', tY, tC, tC', _, tt, measure, _, read⟩ :=
    js_cover_positive_degree_applied_test_l Z source target mc mc' root critical pred pred' lift oa
      level stage closed projectum pC generated κρ lim owner owner' mo mo' map κfixed low length
      extender agree agree' family family' nw space support supportFn hφ cφ η η' parameters
  refine ⟨dC', a', U, U', T, aa', aU, aU', tY, tC, tC', tt, fun pos =>
    ⟨measure.mp pos, fun x hx => (read x).mp hx⟩⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
