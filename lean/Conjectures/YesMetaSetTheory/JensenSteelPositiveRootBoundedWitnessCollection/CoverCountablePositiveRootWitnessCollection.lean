import Conjectures.YesMetaSetTheory.JensenSteelPositiveRootBoundedWitnessCollection.CoverCountablePositiveRootMatrixMeasure
import YesMetaZFC.Model.SetTheory.Internal.UniformizationSource

/-! # Bounded witness collection for the membership fragment of the positive reduct

The matrix is interpreted in the predicate expansion via `pr_base_m`. This
preserves the ordinary membership interpretation while leaving the surrounding
Σ₁ witness transport in the reduct. The target separates the relation over the
actual truth set and bounded witness set, then uniformizes it internally.
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

theoremₛ js_cover_positive_degree_reduct_bounded_witness_collection_l
    {ω κ κ' K₀ K₁ KO KO' C C' R R' c c' π A B A' B' H H' ρ p Y Q d S α β
      O O' V V' b b' σ L L' F F' n D a W : M.Domain}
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
    {m : Nat} (χ : Formula 1 (m + 2))
    (hχ : χ.FreeClosed) (hδ : χ.IsDelta0)
    (η : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := B) pred.1.2.1) m)
    (η' : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := B') pred'.1.2.1) m)
    (parameters : ∀ j, Rd_entry_d (η.bound j).val (η'.bound j).val π)
    (bounded : ∀ (dC' : M.MemberSubset D C') (x : M.Domain) (hx : M.mem x D),
      Formula.satisfies (η'.push ⟨x, dC' x hx⟩) (.existsE (pr_base_m χ)) →
      ∃ (y : M.Domain) (hy : M.mem y W),
        Formula.satisfies
          ((η'.push ⟨x, dC' x hx⟩).push ⟨y, transC' W hW y hy⟩) (pr_base_m χ)) :
    ∃ dC' : M.MemberSubset D C', ∃ a' U U' T e,
      Rd_entry_d a a' σ ∧ Ei_d ω L' a' ∧ Rd_entry_d a U F ∧ Rd_entry_d a' U' F' ∧
      M.mem T Y ∧ M.mem T C ∧ M.mem T C' ∧ M.MemberSubset T D ∧ Rd_entry_d T T σ ∧
      (M.mem T U ↔ M.mem T U') ∧ (∀ x, M.mem x T → Rd_entry_d x x π) ∧
      (∀ x, M.mem x T ↔ ∃ hx : M.mem x D,
        Formula.satisfies (η'.push ⟨x, dC' x hx⟩) (.existsE (pr_base_m χ))) ∧
      M.mem e Y ∧ M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) e D κ ∧
      (∀ x, M.mem x T ↔ ∃ (hx : M.mem x D) (z : M.Domain),
        Rd_entry_d x z e ∧
        Formula.satisfies (η'.push ⟨x, dC' x hx⟩) (.existsE (pr_base_m χ))) ∧
      (∀ x, M.mem x T →
        ∃ (hx : M.mem x D) (hxY : M.mem x Y) (hxC : M.mem x C)
          (w : M.Domain) (hw : M.mem w C)
          (w' : M.Domain) (hw' : M.mem w' C')
          (code z E f : M.Domain),
          Rd_entry_d w w' π ∧
          Formula.satisfies ((η.push ⟨x, stage.initial x hxY⟩).push ⟨w, hw⟩) (pr_base_m χ) ∧
          Formula.satisfies ((η'.push ⟨x, dC' x hx⟩).push ⟨w', hw'⟩) (pr_base_m χ) ∧
          M.mem z ω ∧ Sc_num_d (kp_pair_l (ZF.modelsKP Z)) ω code z ∧
          M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) f ω C' ∧ M.mem f E ∧
          M.IsFunctionSpace (kp_pair_l (ZF.modelsKP Z)) E ω C' ∧ Satisfies_d (kp_pair_l (ZF.modelsKP Z)) ω H' code f ∧
          ∃ zTruth : M.Domain, Rd_entry_d x zTruth e) ∧
      ∃ WitnessRelation WitnessFunction,
        M.mem WitnessRelation C' ∧ M.IsSetRelation (kp_pair_l (ZF.modelsKP Z)) WitnessRelation ∧
        (∀ x y, Rd_entry_d x y WitnessRelation ↔
          ∃ (hx : M.mem x T) (hxC' : M.mem x C') (hy : M.mem y W),
            Formula.satisfies
              ((η'.push ⟨x, hxC'⟩).push
                ⟨y, transC' W hW y hy⟩) (pr_base_m χ)) ∧
        M.mem WitnessFunction C' ∧ Fn0_d T W WitnessFunction ∧
        ∀ x y, Rd_entry_d x y WitnessFunction →
          ∃ (hx : M.mem x T) (hxC' : M.mem x C') (hy : M.mem y W),
            Formula.satisfies
              ((η'.push ⟨x, hxC'⟩).push
                ⟨y, transC' W hW y hy⟩) (pr_base_m χ) := by
  obtain_dep ⟨dC', a', U, U', T, e, aa', support', aU, aU', tY, tC, tC', sub, tt,
      measure, fixed, read, eY, index, codedRead, witness⟩ :=
    js_cover_positive_degree_reduct_coded_matrix_l Z source target mc mc' root critical pred pred' lift
      oa level stage closed projectum pC generated κρ lim owner owner' mo mo' map κfixed low
      length extender agree agree' family family' nw space support supportFn (.bounded (.pure hδ)) (pr_base_closed_l χ hχ) (pr_base_closed_l χ hχ)
      η η' parameters
  let ρ : Env M m :=
    ⟨fun i => (η'.bound i).val, fun _ => W⟩
  have hρ : ∀ i, M.mem (ρ.bound i) C' := fun i => (η'.bound i).property
  let φ : BinarySchema m := { code := closedₛ[by exact hχ] χ }
  have hd : Formula.IsDelta0 φ.code.erase := by
    simpa only [φ, schema_read] using hδ
  obtain_dep ⟨WitnessRelation, hRelation, relation, spec⟩ :=
    sc_relation_source_l Z source.omega transC' mc' theory' φ hd ρ hρ tC' hW
  have point (x y : M.Domain) (hx : M.mem x C') (hy : M.mem y C') :
      φ.denote ρ x y ↔
        Formula.satisfies ((η'.push ⟨x, hx⟩).push ⟨y, hy⟩) (pr_base_m χ) := by
    let assignment := (η'.push ⟨x, hx⟩).push ⟨y, hy⟩
    have boundEq : ((ρ.push x).push y).bound = (pr_env_l (kp_pair_l (ZF.modelsKP Z)) (hs := pred') assignment).bound :=
      funext (Fin.cases rfl (Fin.cases rfl (fun _ => rfl)))
    have pureRead := pr_base_sat_l (kp_pair_l (ZF.modelsKP Z)) (ZF.modelsKP Z) pred' transC' assignment χ hδ
    rw [BinarySchema.denote_iff]
    simp only [φ, schema_read]
    exact (Formula.closed_env_l χ hχ boundEq).trans pureRead.symm
  have relationRead (x y : M.Domain) : Rd_entry_d x y WitnessRelation ↔
      ∃ (hx : M.mem x T) (hxC' : M.mem x C') (hy : M.mem y W),
        Formula.satisfies
          ((η'.push ⟨x, hxC'⟩).push
            ⟨y, transC' W hW y hy⟩) (pr_base_m χ) := by
    rw [spec x y]
    constructor
    · rintro ⟨hx, hy, truth⟩
      exact ⟨hx, transC' T tC' x hx, hy,
        (point x y (transC' T tC' x hx) (transC' W hW y hy)).mp truth⟩
    · rintro ⟨hx, hxC', hy, truth⟩
      exact ⟨hx, hy, (point x y hxC' (transC' W hW y hy)).mpr truth⟩
  have total : ∀ x, M.mem x T → ∃ y, M.mem y W ∧ Rd_entry_d x y WitnessRelation := by
    intro x hx
    obtain_dep ⟨hxD, targetTruth⟩ := (read x).mp hx
    obtain_dep ⟨y, hy, truth⟩ := bounded dC' x hxD targetTruth
    exact ⟨y, hy, (spec x y).mpr ⟨hx, hy,
      (point x y (transC' T tC' x hx) (transC' W hW y hy)).mpr truth⟩⟩
  obtain_dep ⟨WitnessFunction, hFunction, hf, subFunction⟩ :=
    (theory'.algebra_l _ (ZF.modelsKP Z) transC' mc').choice T W WitnessRelation
      tC' hW hRelation total
  refine ⟨dC', a', U, U', T, e, aa', support', aU, aU', tY, tC, tC', sub, tt,
    measure, fixed, read, eY, index, codedRead, witness, WitnessRelation, WitnessFunction,
    hRelation, relation, relationRead, hFunction, hf, ?_⟩
  intro x y hxy
  rcases hxy with ⟨q, code, hq⟩
  exact (relationRead x y).mp ⟨q, code, subFunction q hq⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
