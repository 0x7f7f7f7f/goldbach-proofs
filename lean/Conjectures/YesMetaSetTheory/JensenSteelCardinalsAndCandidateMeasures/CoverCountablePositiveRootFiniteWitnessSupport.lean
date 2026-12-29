import Conjectures.YesMetaSetTheory.JensenSteelPositiveRootPredicateWitnessCollection.CoverCountablePositiveRootPredicateWitnesses
import YesMetaZFC.Model.SetTheory.Internal.UniformizationSource

/-! # 正度归约的实际有限支持见证共同界

取可数有限支撑关系的精确值域，再取三次并集，依次取得函数图中的有序对、
配对的成员和实际坐标。所得目标内集合包含每个真值行的一份见证，可用来
构造原谓词的顺从截口以及真值行上的见证关系与选择图。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 三次并集读取目标源中有限支撑函数图的实际坐标。 -/
theoremₛ positive_root_finite_support_range_bound_l
    {ω κ Ksrc C' R' c' D A' enum supportRel : M.Domain}
    (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ Ksrc C' R')
    (mc' : Smem_d (kp_pair_l (ZF.modelsKP Z)) c' C' R')
    (hEnum : Fn0_d ω D enum)
    (hRel : M.mem supportRel C')
    (hTotal : ∀ i, M.mem i ω → ∃ g, Rd_entry_d i g supportRel)
    (hWitness : ∀ i g, M.mem i ω → Rd_entry_d i g supportRel →
      ∃ q k l x y, M.mem q ω ∧ Fn0_d q C' g ∧
        Rd_entry_d k x g ∧ Rd_entry_d l y g ∧ Rd_entry_d i x enum ∧
        M.mem x y ∧ M.mem y A') :
    ∃ W, M.mem W C' ∧
      ∀ i x, M.mem i ω → Rd_entry_d i x enum →
        M.mem x W ∧ ∃ y, M.mem y W ∧ M.mem x y ∧ M.mem y A' := by
  obtain_dep ⟨R, hR, range⟩ :=
    sc_range_source_l Z target.omega target.transitive mc' target.theory hRel
  let algebra := target.algebra_l (ZF.modelsKP Z)
  obtain_dep ⟨P, hP, unionP⟩ := algebra.union R hR
  obtain_dep ⟨Q, hQ, unionQ⟩ := algebra.union P hP
  obtain_dep ⟨W, hW, unionW⟩ := algebra.union Q hQ
  have coordinate {i g j y : M.Domain} (ig : Rd_entry_d i g supportRel)
      (jy : Rd_entry_d j y g) : M.mem y W := by
    obtain_dep ⟨p, pair, hp⟩ := jy
    have hgR := (range g).mpr ⟨i, ig⟩
    have hpP := (unionP p).mpr ⟨g, hgR, hp⟩
    obtain_dep ⟨q, hqp, hyq⟩ := (kpair_union_l M pair y).mpr (Or.inr rfl)
    exact (unionW y).mpr ⟨q, (unionQ q).mpr ⟨p, hpP, hqp⟩, hyq⟩
  refine ⟨W, hW, ?_⟩
  intro i x hi ix
  obtain_dep ⟨g, ig⟩ := hTotal i hi
  obtain_dep ⟨q, k, l, x', y, _, _, kx, ly, ix', xy, hyA⟩ := hWitness i g hi ig
  have same : x' = x := (fn0_function_l (ZF.modelsKP Z) hEnum).1.2 i x' x ix' ix
  subst x'
  exact ⟨coordinate ig kx, y, coordinate ig ly, xy, hyA⟩

/-- 用实际可数枚举的有限支持函数值域构造目标内共同界，再接入原有谓词
    收集的关系与选择图。结论只要求每个真值行有一个见证进入共同界。 -/
theoremₛ js_cover_positive_degree_reduct_finite_support_witness_collection_l
    {ω κ κ' K₀ K₁ KO KO' C C' R R' c c' π A B A' B' H H' ρ p Y Q d S α β
      O O' V V' b b' σ L L' F F' n D a γ enum supportRel : M.Domain}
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
    (transC' : M.TransitiveSet C') (theory' : Sc_theory_d (kp_pair_l (ZF.modelsKP Z)) ω C' R')
    (targetOrdinal : M.IsOrdinal γ) (targetLevel : Ja_value_d A' γ C')
    {m : Nat} (η : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := B) pred.1.2.1) m)
    (η' : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := B') pred'.1.2.1) m)
    (parameters : ∀ j, Rd_entry_d (η.bound j).val (η'.bound j).val π)
    (hEnum : Fn0_d ω D enum)
    (hEnumCover : ∀ (dC' : M.MemberSubset D C') (x : M.Domain) (hx : M.mem x D),
      Formula.satisfies (η'.push ⟨x, dC' x hx⟩)
        (.existsE positive_root_predicate_witness_matrix) →
      ∃ i, Rd_entry_d i x enum)
    (hRel : M.mem supportRel C')
    (hTotal : ∀ i, M.mem i ω → ∃ g, Rd_entry_d i g supportRel)
    (hWitness : ∀ i g, M.mem i ω → Rd_entry_d i g supportRel →
      ∃ q k l x y, M.mem q ω ∧ Fn0_d q C' g ∧
        Rd_entry_d k x g ∧ Rd_entry_d l y g ∧ Rd_entry_d i x enum ∧
        M.mem x y ∧ M.mem y A') :
    ∃ W, ∃ hW : M.mem W C', ∃ dC' : M.MemberSubset D C', ∃ a' U U' T e,
      Rd_entry_d a a' σ ∧ Ei_d ω L' a' ∧ Rd_entry_d a U F ∧ Rd_entry_d a' U' F' ∧
      M.mem T Y ∧ M.mem T C ∧ M.mem T C' ∧ M.MemberSubset T D ∧ Rd_entry_d T T σ ∧
      (M.mem T U ↔ M.mem T U') ∧ (∀ x, M.mem x T → Rd_entry_d x x π) ∧
      (∀ x, M.mem x T ↔ ∃ hx : M.mem x D,
        Formula.satisfies (η'.push ⟨x, dC' x hx⟩) (.existsE positive_root_predicate_witness_matrix)) ∧
      M.mem e Y ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) e D κ ∧
      (∀ x, M.mem x T ↔ ∃ (hx : M.mem x D) (z : M.Domain),
        Rd_entry_d x z e ∧
        Formula.satisfies (η'.push ⟨x, dC' x hx⟩) (.existsE positive_root_predicate_witness_matrix)) ∧
      (∀ x, M.mem x T →
        ∃ (hx : M.mem x D) (hxY : M.mem x Y) (hxC : M.mem x C)
          (w : M.Domain) (hw : M.mem w C)
          (w' : M.Domain) (hw' : M.mem w' C')
          (code z E f : M.Domain),
          Rd_entry_d w w' π ∧
          Formula.satisfies ((η.push ⟨x, stage.initial x hxY⟩).push ⟨w, hw⟩)
            positive_root_predicate_witness_matrix ∧
          Formula.satisfies ((η'.push ⟨x, dC' x hx⟩).push ⟨w', hw'⟩)
            positive_root_predicate_witness_matrix ∧
          M.mem z ω ∧ Sc_num_d (kp_pair_l (ZF.modelsKP Z)) ω code z ∧
          M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) f ω C' ∧ M.mem f E ∧
          M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) E ω C' ∧ Satisfies_d (kp_pair_l (ZF.modelsKP Z)) ω H' code f ∧
          ∃ zTruth : M.Domain, Rd_entry_d x zTruth e) ∧
      ∃ Vslice, M.mem Vslice C' ∧ M.MemberSubset Vslice W ∧
        (∀ y, M.mem y Vslice ↔ M.mem y W ∧ M.mem y A') ∧
        ∃ WitnessRelation WitnessFunction,
          M.mem WitnessRelation C' ∧ M.IsSetRelation (kp_pair_l (ZF.modelsKP Z)) WitnessRelation ∧
          (∀ x y, Rd_entry_d x y WitnessRelation ↔
            ∃ (hx : M.mem x T) (hxC' : M.mem x C') (hy : M.mem y W),
              Formula.satisfies
                ((η'.push ⟨x, hxC'⟩).push
                  ⟨y, transC' W hW y hy⟩) positive_root_predicate_witness_matrix) ∧
          M.mem WitnessFunction C' ∧ Fn0_d T W WitnessFunction ∧
          (∀ x, M.mem x T → ∃ y, M.mem y W ∧ Rd_entry_d x y WitnessFunction) ∧
          ∀ x y, Rd_entry_d x y WitnessFunction →
            ∃ (hx : M.mem x T) (hxC' : M.mem x C') (hy : M.mem y W),
              Formula.satisfies
                ((η'.push ⟨x, hxC'⟩).push
                  ⟨y, transC' W hW y hy⟩) positive_root_predicate_witness_matrix := by
  have targetClosed : Ra_closed_d A' C' :=
    ja_value_closed_l (ZF.models_kpi_l Z) targetOrdinal targetLevel
  have hD : M.mem D C' := target.space_mem_l Z nw space
  obtain_dep ⟨W, hW, supportContains⟩ :=
    positive_root_finite_support_range_bound_l Z target mc' hEnum hRel hTotal hWitness
  have bounded : ∀ (dC' : M.MemberSubset D C') (x : M.Domain) (hx : M.mem x D),
      Formula.satisfies (η'.push ⟨x, dC' x hx⟩)
        (.existsE positive_root_predicate_witness_matrix) →
      ∃ (y : M.Domain) (hy : M.mem y W),
        Formula.satisfies
          ((η'.push ⟨x, dC' x hx⟩).push ⟨y, transC' W hW y hy⟩)
            positive_root_predicate_witness_matrix := by
    intro dC' x hx truth
    obtain_dep ⟨i, ix⟩ := hEnumCover dC' x hx truth
    have hi : M.mem i ω := (hEnum.bound_l ix).1
    obtain_dep ⟨_, y, hyW, hxy, hyA⟩ := supportContains i x hi ix
    have hxC' : M.mem x C' := transC' D hD x hx
    have hyC' : M.mem y C' := transC' W hW y hyW
    have baseRead :
        Formula.satisfies ((η'.push ⟨x, hxC'⟩).push ⟨y, hyC'⟩)
          (pr_base_m (.mem (.bound 1) .newest)) ↔ M.mem x y := by
      rw [pr_base_sat_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) pred' transC' _ _ (.mem ..)]
      simp only [Formula.satisfies_mem_iff, pr_eval_l] <;> rfl
    have markRead :
        Formula.satisfies ((η'.push ⟨x, hxC'⟩).push ⟨y, hyC'⟩)
          (.mem .newest .newest) ↔ M.mem y A' := by
      rw [Formula.satisfies_mem_iff]
      exact (spred_read_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) pred' y y).1
    have matrixTruth :
        Formula.satisfies ((η'.push ⟨x, hxC'⟩).push ⟨y, hyC'⟩)
          positive_root_predicate_witness_matrix := by
      rw [positive_root_predicate_witness_matrix, Formula.satisfies_conj_iff,
        baseRead, markRead]
      exact ⟨hxy, hyA⟩
    exact ⟨y, hyW, matrixTruth⟩
  refine ⟨W, hW, ?_⟩
  exact js_cover_positive_degree_reduct_predicate_witness_collection_l Z source target mc mc'
    root critical pred pred' lift oa level stage closed projectum pC generated κρ lim
    owner owner' mo mo' map κfixed low length extender agree agree' family family' nw
    space support supportFn transC' theory' hW targetClosed (fun _ h => h) hW
    η η' parameters bounded

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
