import Conjectures.YesMetaSetTheory.JensenSteelPositiveRootPredicateWitnessCollection.CoverCountablePositiveRootPredicateWitnesses
import YesMetaZFC.Model.SetTheory.Internal.UniformizationSource

/-! # 正度归约的闭层内部谓词见证池

对目标内已经集合化的谓词截面，从原测度一集合的真实行分离其全部见证，
再在目标源内构造二元见证关系与选择函数。所用谓词截面本身需属于目标源。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

theoremₛ js_cover_positive_degree_reduct_internal_predicate_collection_l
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
    (transC' : M.TransitiveSet C') (theory' : Sc_theory_d (kp_pair_l (ZF.modelsKP Z)) ω C' R')
    (predicateMem : M.mem A' C')
    {m : Nat} (η : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := B) pred.1.2.1) m)
    (η' : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := B') pred'.1.2.1) m)
    (parameters : ∀ j, Rd_entry_d (η.bound j).val (η'.bound j).val π) :
    ∃ dC' : M.MemberSubset D C', ∃ a' U U' T e,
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
      ∃ W, ∃ hW : M.mem W C',
        (∀ x y, M.mem x T → M.mem x y → M.mem y A' → M.mem y W) ∧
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
  have hχ : (positive_root_predicate_witness_matrix (m := m)).FreeClosed := by
    have hmem : (Definitional.Formula.mem (.bound 1) .newest : Formula 1 (m + 1 + 1)).FreeClosed :=
      ⟨rfl, rfl⟩
    have hmark : (Definitional.Formula.mem .newest .newest : Formula 1 (m + 1 + 1)).FreeClosed :=
      ⟨rfl, rfl⟩
    unfold positive_root_predicate_witness_matrix
    exact ⟨pr_base_closed_l _ hmem, hmark⟩
  have hψ : Pr_sigma1_d (positive_root_predicate_witness_matrix (m := m)) := by
    have hδmem : Formula.IsDelta0 (.mem (.bound 1) .newest : Formula 1 (m + 1 + 1)) := .mem ..
    unfold positive_root_predicate_witness_matrix
    exact .bounded (.conj (.pure hδmem) (.predicate .newest))
  obtain_dep ⟨dC', a', U, U', T, e, aa', support', aU, aU', tY, tC, tC', sub, tt,
      measure, fixed, read, eY, index, codedRead, witness⟩ :=
    js_cover_positive_degree_reduct_coded_matrix_l Z source target mc mc' root critical pred pred' lift
      oa level stage closed projectum pC generated κρ lim owner owner' mo mo' map κfixed low
      length extender agree agree' family family' nw space support supportFn hψ hχ hχ
      η η' parameters
  have rowWitness (x : M.Domain) (hxD : M.mem x D)
      (truth : Formula.satisfies (η'.push ⟨x, dC' x hxD⟩)
        (.existsE positive_root_predicate_witness_matrix)) :
      ∃ y : (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := B') pred'.1.2.1).Domain,
        M.mem x y.val ∧ M.mem y.val A' ∧
        Formula.satisfies ((η'.push ⟨x, dC' x hxD⟩).push y)
          positive_root_predicate_witness_matrix := by
    obtain ⟨y, matrixTruth⟩ := (Formula.satisfies_exists_iff _ _).mp truth
    have matrixTruth' := matrixTruth
    rw [positive_root_predicate_witness_matrix, Formula.satisfies_conj_iff] at matrixTruth
    let assignment := (η'.push ⟨x, dC' x hxD⟩).push y
    have base : Formula.satisfies assignment (pr_base_m (.mem (.bound 1) .newest)) ↔
        M.mem x y.val := by
      rw [pr_base_sat_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) pred' transC' assignment _ (.mem ..)]
      simp only [Formula.satisfies_mem_iff, pr_eval_l] <;> rfl
    have mark : Formula.satisfies assignment (.mem .newest .newest) ↔ M.mem y.val A' := by
      rw [Formula.satisfies_mem_iff]
      exact (spred_read_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) pred' y.val y.val).1
    exact ⟨y, base.mp matrixTruth.1, mark.mp matrixTruth.2, matrixTruth'⟩
  let poolCode : Formula 1 2 := .existsMem (.bound 1) (.mem .newest (.bound 1))
  have poolClosed : poolCode.FreeClosed := by
    simp [poolCode, Definitional.Formula.FreeClosed]
  let poolSchema : UnarySchema 1 := { code := closedₛ[by exact poolClosed] poolCode }
  let poolEnv : Env M 1 := ⟨fun _ => T, fun _ => T⟩
  have poolDelta : Formula.IsDelta0 poolSchema.code.erase := by
    simpa only [poolSchema, poolCode, schema_read] using
      (Formula.IsDelta0.existsMem (.bound 1) (.mem .newest (.bound 1)) :
        (.existsMem (.bound 1) (.mem .newest (.bound 1)) : Formula 1 2).IsDelta0)
  obtain_dep ⟨W, hW, poolRead⟩ :=
    sc_separate_source_l (kp_pair_l (ZF.modelsKP Z)) Z target.omega transC' mc' theory' poolSchema poolDelta
      poolEnv (fun _ => tC') predicateMem
  have poolSpec (y : M.Domain) : M.mem y W ↔ M.mem y A' ∧
      ∃ x, M.mem x T ∧ M.mem x y := by
    rw [poolRead y, UnarySchema.denote_iff]
    simp only [poolSchema, poolCode, schema_read, Formula.satisfies_existsMem_iff, Formula.satisfies_mem_iff]
    rfl
  have pool x y (hx : M.mem x T) (hxy : M.mem x y) (hyA : M.mem y A') :
      M.mem y W := (poolSpec y).mpr ⟨hyA, x, hx, hxy⟩
  let ρ : Env M 1 := ⟨fun _ => A', fun _ => A'⟩
  have hρ : ∀ i, M.mem (ρ.bound i) C' := fun _ => predicateMem
  have hθ : positive_root_predicate_slice_matrix.FreeClosed := by
    have hmem : (Definitional.Formula.mem (.bound 1) .newest : Formula 1 3).FreeClosed :=
      ⟨rfl, rfl⟩
    have hmark : (Definitional.Formula.mem .newest (.bound 2) : Formula 1 3).FreeClosed :=
      ⟨rfl, rfl⟩
    unfold positive_root_predicate_slice_matrix
    exact ⟨hmem, hmark⟩
  have hδθ : positive_root_predicate_slice_matrix.IsDelta0 := by
    unfold positive_root_predicate_slice_matrix
    exact .conj (.mem ..) (.mem ..)
  let φ : BinarySchema 1 := {
    code := closedₛ[by exact hθ] positive_root_predicate_slice_matrix }
  have hd : Formula.IsDelta0 φ.code.erase := by
    simpa only [φ, schema_read] using hδθ
  obtain ⟨WitnessRelation, hRelation, relation, spec⟩ :=
    sc_relation_source_l Z target.omega transC' mc' theory' φ hd ρ hρ tC' hW
  have point (x y : M.Domain) (hxC' : M.mem x C') (hyW : M.mem y W) :
      φ.denote ρ x y ↔
        Formula.satisfies
          ((η'.push ⟨x, hxC'⟩).push ⟨y, transC' W hW y hyW⟩)
            positive_root_predicate_witness_matrix := by
    let assignment := (η'.push ⟨x, hxC'⟩).push ⟨y, transC' W hW y hyW⟩
    have base : Formula.satisfies assignment (pr_base_m (.mem (.bound 1) .newest)) ↔
        M.mem x y := by
      rw [pr_base_sat_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) pred' transC' assignment _ (.mem ..)]
      simp only [Formula.satisfies_mem_iff, pr_eval_l] <;> rfl
    have mark : Formula.satisfies assignment (.mem .newest .newest) ↔ M.mem y A' := by
      rw [Formula.satisfies_mem_iff]
      exact (spred_read_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) pred' y y).1
    rw [BinarySchema.denote_iff]
    simp only [φ, schema_read, positive_root_predicate_slice_matrix,
      Formula.satisfies_conj_iff, Formula.satisfies_mem_iff]
    change (M.mem x y ∧ M.mem y A') ↔
      Formula.satisfies assignment positive_root_predicate_witness_matrix
    rw [positive_root_predicate_witness_matrix, Formula.satisfies_conj_iff, base, mark]
  have relationRead (x y : M.Domain) : Rd_entry_d x y WitnessRelation ↔
      ∃ (hx : M.mem x T) (hxC' : M.mem x C') (hy : M.mem y W),
        Formula.satisfies
          ((η'.push ⟨x, hxC'⟩).push ⟨y, transC' W hW y hy⟩)
            positive_root_predicate_witness_matrix := by
    rw [spec x y]
    constructor
    · rintro ⟨hx, hy, truth⟩
      exact ⟨hx, transC' T tC' x hx, hy,
        (point x y (transC' T tC' x hx) hy).mp truth⟩
    · rintro ⟨hx, hxC', hy, truth⟩
      exact ⟨hx, hy, (point x y hxC' hy).mpr truth⟩
  have total : ∀ x, M.mem x T → ∃ y, M.mem y W ∧ Rd_entry_d x y WitnessRelation := by
    intro x hx
    obtain ⟨hxD, targetTruth⟩ := (read x).mp hx
    obtain ⟨y, hxy, hyA, targetMatrix⟩ := rowWitness x hxD targetTruth
    have hyW : M.mem y.val W := pool x y.val hx hxy hyA
    exact ⟨y.val, hyW, (spec x y.val).mpr ⟨hx, hyW,
      (point x y.val (transC' T tC' x hx) hyW).mpr targetMatrix⟩⟩
  obtain ⟨WitnessFunction, hFunction, hf, subFunction⟩ :=
    (theory'.algebra_l _ (ZF.modelsKP Z) transC' mc').choice T W WitnessRelation
      tC' hW hRelation total
  have functionTotal : ∀ x, M.mem x T →
      ∃ y, M.mem y W ∧ Rd_entry_d x y WitnessFunction := by
    intro x hx
    obtain ⟨y, hy, q, hq, hpair⟩ := hf.2.1 x hx
    exact ⟨y, hy, ⟨q, hq, hpair⟩⟩
  have sliceRead (y : M.Domain) :
      M.mem y W ↔ M.mem y W ∧ M.mem y A' :=
    ⟨fun hy => ⟨hy, ((poolSpec y).mp hy).1⟩, And.left⟩
  refine ⟨dC', a', U, U', T, e, aa', support', aU, aU', tY, tC, tC', sub, tt,
    measure, fixed, read, eY, index, codedRead, witness, W, hW, pool,
    W, hW, fun _ hy => hy, sliceRead, WitnessRelation, WitnessFunction,
    hRelation, relation, relationRead, hFunction, hf, functionTotal, ?_⟩
  intro x y hxy
  rcases hxy with ⟨q, code, hq⟩
  exact (relationRead x y).mp ⟨q, code, subFunction q hq⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
