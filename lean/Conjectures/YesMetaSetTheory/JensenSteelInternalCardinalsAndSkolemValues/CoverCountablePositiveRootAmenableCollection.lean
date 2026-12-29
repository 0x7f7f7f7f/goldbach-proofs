import Conjectures.YesMetaSetTheory.JensenSteelPositiveRootPredicateWitnessCollection.CoverCountablePositiveRootPredicateWitnesses
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHierarchy

/-! # 正度归约的顺从目标层共同界见证收集

目标载体是实际的谓词 Jensen 层，因此对谓词的 rudimentary 截口封闭。 reduced
source 提供的目标内共同界池先取精确值域及其并集，再在该共同界上取谓词
截口；随后只用这个目标内截口构造见证关系与选择函数。原 Σ₁ 行、测度编码
和谓词真值仍由原有归约定理提供。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 目标内共同界池的精确值域及其并集仍是目标内集合，并包住池中每个界。 -/
theoremₛ positive_root_amenable_pool_envelope_l
    {ω c C' R' pool : M.Domain}
    (hω : M.IsOmega ω) (transC' : M.TransitiveSet C')
    (mc' : Smem_d (kp_pair_l (ZF.modelsKP Z)) c C' R') (theory' : Sc_theory_d (kp_pair_l (ZF.modelsKP Z)) ω C' R')
    (poolMem : M.mem pool C') :
    ∃ W, M.mem W C' ∧
      ∀ x y b, Rd_entry_d x b pool → M.mem y b → M.mem y W := by
  obtain_dep ⟨R, hR, range⟩ := sc_range_source_l Z hω transC' mc' theory' poolMem
  obtain_dep ⟨W, hW, union⟩ := (theory'.algebra_l _ (ZF.modelsKP Z) transC' mc').union R hR
  refine ⟨W, hW, ?_⟩
  intro x y b hxb hyb
  exact (union y).mpr ⟨b, (range b).mpr ⟨x, hxb⟩, hyb⟩

/-- 在顺从 Jensen 目标层中，用 reduced source 的目标内共同界池收集原正度
谓词见证。这里不要求谓词本身属于目标，也不把谓词截口作为假设。 -/
theoremₛ js_cover_positive_degree_reduct_amenable_predicate_collection_l
    {ω κ κ' K₀ K₁ KO KO' C C' R R' c c' π A B A' B' H H' ρ p Y Q d S α β
      O O' V V' b b' σ L L' F F' n D a γ pool : M.Domain}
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
    (poolMem : M.mem pool C')
    {m : Nat} (η : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := B) pred.1.2.1) m)
    (η' : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := B') pred'.1.2.1) m)
    (parameters : ∀ j, Rd_entry_d (η.bound j).val (η'.bound j).val π)
    (poolBound : ∀ (dC' : M.MemberSubset D C') (x y : M.Domain) (hx : M.mem x D),
      Formula.satisfies (η'.push ⟨x, dC' x hx⟩)
        (.existsE positive_root_predicate_witness_matrix) →
      M.mem x y → M.mem y A' →
      ∃ b, Rd_entry_d x b pool ∧ M.mem y b) :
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
  have targetClosed : Ra_closed_d A' C' :=
    ja_value_closed_l (ZF.models_kpi_l Z) targetOrdinal targetLevel
  obtain_dep ⟨W, hW, poolEnvelope⟩ :=
    positive_root_amenable_pool_envelope_l Z target.omega transC' mc' theory' poolMem
  have poolContains x y (hx : M.mem x T) (hxy : M.mem x y) (hyA : M.mem y A') :
      M.mem y W := by
    obtain_dep ⟨hxD, targetTruth⟩ := (read x).mp hx
    obtain_dep ⟨b, hxb, hyb⟩ := poolBound dC' x y hxD targetTruth hxy hyA
    exact poolEnvelope x y b hxb hyb
  obtain_dep ⟨Vslice, hVsliceC', hVsliceW, slice⟩ :=
    positive_root_predicate_slice_l Z targetClosed (fun _ h => h) hW
  let ρ : Env M 1 := ⟨fun _ => Vslice, fun _ => Vslice⟩
  have hρ : ∀ i, M.mem (ρ.bound i) C' := fun _ => hVsliceC'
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
  obtain_dep ⟨WitnessRelation, hRelation, relation, spec⟩ :=
    sc_relation_source_l Z target.omega transC' mc' theory' φ hd ρ hρ tC' hW
  have baseRead (x y : M.Domain) (hxC' : M.mem x C') (hyC' : M.mem y C') :
      Formula.satisfies ((η'.push ⟨x, hxC'⟩).push ⟨y, hyC'⟩)
        (pr_base_m (.mem (.bound 1) .newest)) ↔ M.mem x y := by
    rw [pr_base_sat_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) pred' transC' _ _ (.mem ..)]
    simp only [Formula.satisfies_mem_iff, pr_eval_l] <;> rfl
  have markRead (x y : M.Domain) (hxC' : M.mem x C') (hyC' : M.mem y C') :
      Formula.satisfies ((η'.push ⟨x, hxC'⟩).push ⟨y, hyC'⟩)
        (.mem .newest .newest) ↔ M.mem y A' := by
    rw [Formula.satisfies_mem_iff]
    exact (spred_read_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) pred' y y).1
  have matrixRead (x y : M.Domain) (hxC' : M.mem x C') (hyC' : M.mem y C') :
      Formula.satisfies ((η'.push ⟨x, hxC'⟩).push ⟨y, hyC'⟩)
        positive_root_predicate_witness_matrix ↔ M.mem x y ∧ M.mem y A' := by
    rw [positive_root_predicate_witness_matrix, Formula.satisfies_conj_iff,
      baseRead x y hxC' hyC', markRead x y hxC' hyC']
  have point (x y : M.Domain) (hxC' : M.mem x C') (hyW : M.mem y W) :
      φ.denote ρ x y ↔
        Formula.satisfies
          ((η'.push ⟨x, hxC'⟩).push ⟨y, transC' W hW y hyW⟩)
            positive_root_predicate_witness_matrix := by
    let assignment := (η'.push ⟨x, hxC'⟩).push ⟨y, transC' W hW y hyW⟩
    have slicePoint : M.mem y Vslice ↔ M.mem y A' := by
      constructor
      · intro hyV
        exact ((slice y).mp hyV).2
      · intro hyA'
        exact (slice y).mpr ⟨hyW, hyA'⟩
    rw [BinarySchema.denote_iff]
    simp only [φ, schema_read, positive_root_predicate_slice_matrix,
      Formula.satisfies_conj_iff, Formula.satisfies_mem_iff]
    change (M.mem x y ∧ M.mem y Vslice) ↔
      Formula.satisfies assignment positive_root_predicate_witness_matrix
    rw [matrixRead x y hxC' (transC' W hW y hyW)]
    exact and_congr Iff.rfl slicePoint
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
    obtain_dep ⟨hxD, targetTruth⟩ := (read x).mp hx
    obtain_dep ⟨y, matrixTruth⟩ := (Formula.satisfies_exists_iff _ _).mp targetTruth
    have hxC' : M.mem x C' := transC' T tC' x hx
    obtain_dep ⟨hxy, hyA⟩ := (matrixRead x y.val hxC' y.property).mp matrixTruth
    obtain_dep ⟨b, hxb, hyb⟩ := poolBound dC' x y.val hxD targetTruth hxy hyA
    have hyW : M.mem y.val W := poolEnvelope x y.val b hxb hyb
    exact ⟨y.val, hyW, (spec x y.val).mpr ⟨hx, hyW,
      (point x y.val hxC' hyW).mpr matrixTruth⟩⟩
  obtain_dep ⟨WitnessFunction, hFunction, hf, subFunction⟩ :=
    (theory'.algebra_l _ (ZF.modelsKP Z) transC' mc').choice T W WitnessRelation
      tC' hW hRelation total
  have functionTotal : ∀ x, M.mem x T →
      ∃ y, M.mem y W ∧ Rd_entry_d x y WitnessFunction := by
    intro x hx
    obtain_dep ⟨y, hy, q, hq, hpair⟩ := hf.2.1 x hx
    exact ⟨y, hy, ⟨q, hq, hpair⟩⟩
  refine ⟨dC', a', U, U', T, e, aa', support', aU, aU', tY, tC, tC', sub, tt,
    measure, fixed, read, eY, index, codedRead, witness, W, hW, poolContains,
    Vslice, hVsliceC', hVsliceW, slice, WitnessRelation, WitnessFunction,
    hRelation, relation, relationRead, hFunction, hf, functionTotal, ?_⟩
  intro x y hxy
  rcases hxy with ⟨q, code, hq⟩
  exact (relationRead x y).mp ⟨q, code, subFunction q hq⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
