import Conjectures.YesMetaSetTheory.JensenSteelPositiveRootSupportCodeInjection.CoverCountablePositiveRootMatrixMeasure
import YesMetaZFC.Model.SetTheory.Internal.UniformizationSource

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

noncomputable def positive_root_predicate_witness_matrix {m : Nat} : Formula 1 (m + 1 + 1) :=
  .conj (pr_base_m (.mem (.bound 1) .newest)) (.mem .newest .newest)

noncomputable def positive_root_predicate_slice_matrix : Formula 1 3 :=
  .conj (.mem (.bound 1) .newest) (.mem .newest (.bound 2))

include Z in
theoremₛ positive_root_predicate_slice_l
    {A' W Y' C' : M.Domain}
    (closed : Ra_closed_d A' Y')
    (initial : M.MemberSubset Y' C')
    (hW : M.mem W Y') :
    ∃ V, M.mem V C' ∧ M.MemberSubset V W ∧
      ∀ y, M.mem y V ↔ M.mem y W ∧ M.mem y A' := by
  obtain ⟨V, cut⟩ := ra_cut_exists_l (ZF.modelsKP Z) A' W
  have hV : M.mem V Y' := closed.2 W hW V cut
  refine ⟨V, initial V hV, ?_, ?_⟩
  · intro y hy
    exact (((ra_cut_iff_l.mp cut) y).mp hy).1
  · intro y
    exact (ra_cut_iff_l.mp cut) y

theoremₛ js_cover_positive_degree_reduct_predicate_witness_collection_l
    {ω κ κ' K₀ K₁ KO KO' C C' R R' c c' π A B A' B' H H' ρ p Y Q d S α β
      O O' V V' b b' σ L L' F F' n D a W Y' : M.Domain}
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
    (hW : M.mem W C')
    (targetClosed : Ra_closed_d A' Y')
    (targetInitial : M.MemberSubset Y' C')
    (hWY : M.mem W Y')
    {m : Nat} (η : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := B) pred.1.2.1) m)
    (η' : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := B') pred'.1.2.1) m)
    (parameters : ∀ j, Rd_entry_d (η.bound j).val (η'.bound j).val π)
    (bounded : ∀ (dC' : M.MemberSubset D C') (x : M.Domain) (hx : M.mem x D),
      Formula.satisfies (η'.push ⟨x, dC' x hx⟩) (.existsE positive_root_predicate_witness_matrix) →
      ∃ (y : M.Domain) (hy : M.mem y W),
        Formula.satisfies
          ((η'.push ⟨x, dC' x hx⟩).push ⟨y, transC' W hW y hy⟩)
            positive_root_predicate_witness_matrix) :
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
  obtain_dep ⟨Vslice, hVsliceC', hVsliceW, slice⟩ :=
    positive_root_predicate_slice_l Z targetClosed targetInitial hWY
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
    sc_relation_source_l Z source.omega transC' mc' theory' φ hd ρ hρ tC' hW
  have point (x y : M.Domain) (hxC' : M.mem x C') (hyW : M.mem y W) :
      φ.denote ρ x y ↔
        Formula.satisfies
          ((η'.push ⟨x, hxC'⟩).push ⟨y, transC' W hW y hyW⟩)
            positive_root_predicate_witness_matrix := by
    let assignment := (η'.push ⟨x, hxC'⟩).push ⟨y, transC' W hW y hyW⟩
    have base : Formula.satisfies assignment
        (pr_base_m (.mem (.bound 1) .newest)) ↔ M.mem x y := by
      rw [pr_base_sat_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) pred' transC' assignment _ (.mem ..)]
      simp only [Formula.satisfies_mem_iff, pr_eval_l] <;> rfl
    have mark : Formula.satisfies assignment (.mem .newest .newest) ↔ M.mem y A' := by
      rw [Formula.satisfies_mem_iff]
      exact (spred_read_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) pred' y y).1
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
    rw [positive_root_predicate_witness_matrix, Formula.satisfies_conj_iff,
      base, mark, slicePoint]
  have relationRead (x y : M.Domain) : Rd_entry_d x y WitnessRelation ↔
      ∃ (hx : M.mem x T) (hxC' : M.mem x C') (hy : M.mem y W),
        Formula.satisfies
          ((η'.push ⟨x, hxC'⟩).push
            ⟨y, transC' W hW y hy⟩) positive_root_predicate_witness_matrix := by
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
    obtain_dep ⟨y, hy, truth⟩ := bounded dC' x hxD targetTruth
    exact ⟨y, hy, (spec x y).mpr ⟨hx, hy,
      (point x y (transC' T tC' x hx) hy).mpr truth⟩⟩
  obtain_dep ⟨WitnessFunction, hFunction, hf, subFunction⟩ :=
    (theory'.algebra_l _ (ZF.modelsKP Z) transC' mc').choice T W WitnessRelation
      tC' hW hRelation total
  have functionTotal : ∀ x, M.mem x T →
      ∃ y, M.mem y W ∧ Rd_entry_d x y WitnessFunction := by
    intro x hx
    obtain_dep ⟨y, hy, q, hq, hpair⟩ := hf.2.1 x hx
    exact ⟨y, hy, ⟨q, hq, hpair⟩⟩
  refine ⟨dC', a', U, U', T, e, aa', support', aU, aU', tY, tC, tC', sub, tt,
    measure, fixed, read, eY, index, codedRead, witness, Vslice, hVsliceC', hVsliceW, slice,
    WitnessRelation, WitnessFunction, hRelation, relation, relationRead, hFunction, hf,
    functionTotal, ?_⟩
  intro x y hxy
  rcases hxy with ⟨q, code, hq⟩
  exact (relationRead x y).mp ⟨q, code, subFunction q hq⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
