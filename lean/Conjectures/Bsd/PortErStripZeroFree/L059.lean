import Conjectures.Bsd.PortErStripZeroFree.L011
import Conjectures.Bsd.PortErStripZeroFree.L017
import Conjectures.Bsd.PortErStripZeroFree.L029
import Conjectures.Bsd.PortErStripZeroFree.L038

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- CurveSquare/Symmetry.lean
section
namespace GaussianFoundations.Rules.Factor
open Filter Topology GaussianFoundations.Flow
variable {L : Lin} [World L] {Z : Flow} {C : Square L Z} {F G : Factor C} {φ₁ φ₂ α₁ α₂ χ ψ : Z → ℝ}

private theorem le_iff (F G : Factor C) {D : L.Sub Unit} (c : C.Const D) (p₁ : IsProfile φ₁) (p₂ : IsProfile φ₂) (q₁ : IsProfile α₁) (q₂ : IsProfile α₂) :
    ∀ᶠ y in C.generic, D ⊓ F.K φ₁ ⊓ G.K φ₂ ≤ F.K α₁ ⊔ G.K α₂ ↔
      D ⊓ F.van (C.graph y φ₁) ⊓ G.van (C.graph y φ₂) ≤ F.van (C.graph y α₁) ⊔ G.van (C.graph y α₂) := by
  filter_upwards [F.val_K, G.val_K, C.eventually_dom (C.const_alg c), C.val_const c] with y f g d e
  have := (f _ p₁).1; have := (f _ q₁).1; have := (g _ p₂).1; have := (g _ q₂).1
  rw [← (C.val y).le_iff (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))))]
  simp (disch := (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) only [PHom.map_inf, PHom.map_sup, e, (f _ p₁).2, (f _ q₁).2, (g _ p₂).2, (g _ q₂).2]

private theorem half (d : Disjoint F.sites G.sites) (h : IsProfile ψ) (q₁ : IsProfile α₁) (q₂ : IsProfile α₂) (fits : Fits C.box ψ α₁ α₂)
    (p₂ : IsProfile φ₂) : G.Γ (F.K ψ) ⊓ F.K 0 ⊓ G.K φ₂ ≤ F.K α₁ ⊔ G.K (φ₂ + α₂) := by
  obtain ⟨y, i, z⟩ := ((le_iff F G (G.const_Γ (F.K ψ)) .zero p₂ q₁ (p₂.add q₂)).and
    (F.len_box h q₁ q₂ fits (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) (peak_le (F.K ψ) G.width))).exists
  have := (G.excess_le_length (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) (C.graph y φ₂) _).trans z
  rw [G.Γ_peak (F.K ψ), ← C.graph_add y p₂ q₂] at this
  exact i.2 (le_trans (by order) (excess_eq_zero₂.1 ((nonpos_of_mul_nonpos_right this G.width_pos).antisymm (by simp))))

theorem symm (d : Disjoint F.sites G.sites) (h : IsOpenProfile ψ) : G.Γ (F.K ψ) = F.Γ (G.K (Z.adj ψ)) := by
  suffices k : ∀ {F G : Factor C} {ψ}, Disjoint F.sites G.sites → IsOpenProfile ψ → G.Γ (F.K ψ) ≤ F.Γ (G.K (Z.adj ψ)) from
    (k d h).antisymm (by simpa using k d.symm h.adj)
  refine fun {F G ψ} d h => excess_eq_zero₂.1 (le_antisymm (le_of_forall_gt_imp_ge_of_dense fun ε hε => ?_) (by simp))
  obtain ⟨η, hη, usc⟩ := F.excess_sections_upperSemicontinuous (G.K (Z.adj ψ)) hε
  obtain ⟨χ, e, w, near⟩ := G.exists_elementary h.adj hη
  obtain ⟨δ, hδ, fits⟩ := C.exists_fits (ψ := ψ) (by simpa using w.adj) h
  refine le_trans (excess_mono₃ ?_ le_rfl) (usc _ (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) near)
  refine F.of_values (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) (G.subbundle_K_of_elementary e) (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) fun ε hε => ⟨δ, hδ, fun α t => ?_⟩
  rw [excess_eq_zero₂.2 (by simpa using half d h.profile t.1 w.1 (by simpa using fits 1 1 α t) .zero)]
  exact mul_nonneg hε.le (mass_nonneg t.1)

variable [C.Wide]

theorem triangle (d : Disjoint F.sites G.sites) (h : IsOpenProfile ψ) (q₁ : IsProfile α₁) (q₂ : IsProfile α₂) (fits : Fits C.box ψ α₁ α₂)
    (p₁ : IsProfile φ₁) (p₂ : IsProfile φ₂) : G.Γ (F.K ψ) ⊓ F.K φ₁ ⊓ G.K φ₂ ≤ F.K (φ₁ + α₁) ⊔ G.K (φ₂ + α₂) := by
  choose W wide dis using fun n : ℕ => C.exists_factor G.countable (n + mass α₁)
  obtain ⟨y, i, j⟩ := ((le_iff F G (G.const_Γ (F.K ψ)) p₁ p₂ (p₁.add q₁) (p₂.add q₂)).and
    (eventually_countable_forall.2 fun n => (W n).val_K.and (le_iff (W n) G (G.const_Γ ((W n).K ψ)) .zero p₂ q₁ (p₂.add q₂)))).exists
  obtain ⟨B, e⟩ : ∃ B, B = peak (G.K (Z.adj ψ) ⊓ G.van (C.graph y φ₂)) F.width := ⟨_, rfl⟩
  have r : C.Reg B := by rw [e]; (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))
  have b : Bdl B := by rw [e]; (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))
  have o : On G.sites B := by rw [e]; (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))
  have z : C.len (C.graph y α₁) B (G.van (C.graph y (φ₂ + α₂))) ≤ 0 := by
    refine ge_of_tendsto' ((tendsto_h1 (isSubbundlePair_bot b)).comp tendsto_natCast_atTop_atTop) fun n => ?_
    have d := dis n
    have k := (j n).2.1 (half d.symm h.profile q₁ q₂ fits p₂)
    rw [← ((j n).1 0 .zero).2, K_zero, PHom.map_top, inf_top_eq, symm d.symm h, ← (W n).Γ_eq (G.van (C.graph y φ₂)), ← Γ_inf] at k
    refine ((W n).length_le_excess r b (On.compl o d.symm) (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) _).trans ?_
    rw [sup_comm, excess_eq_zero₂.2 (((W n).Γ_mono (e.trans_le (peak_le ..))).trans k), mul_zero, zero_add, C.degree_graph y q₁]
    exact h1_anti (isSubbundlePair_bot b) (by linarith [wide n])
  have := (F.excess_le_length r b (On.compl o d) (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) (C.graph y φ₁) _).trans z
  rw [e, F.Γ_peak (G.K _ ⊓ G.van _), ← C.graph_add y p₁ q₁, Γ_inf, ← symm d h, F.Γ_eq (G.van _)] at this
  rw [i, inf_right_comm, sup_comm]
  exact excess_eq_zero₂.1 ((nonpos_of_mul_nonpos_right this F.width_pos).antisymm (by simp))

variable (C) in
theorem leading_shift (w : Within χ ψ) (h : IsOpenProfile ψ) : ∃ δ > 0, ∀ {F G : Factor C}, Disjoint F.sites G.sites → ∀ t {z α φ₁ φ₂}, Thin δ z α →
    IsProfile φ₁ → IsProfile φ₂ → G.Γ (F.K (Z.shift t ψ)) ⊓ F.K φ₁ ⊓ G.K φ₂ ≤ F.K (φ₁ + α) ⊔ G.K (φ₂ + Z.shift z (Z.adj (Z.shift t χ))) :=
  (C.exists_fits w h).imp fun _ k => ⟨k.1, fun d t z α _ _ a => triangle d (h.shift t) a.1 ((w.1.shift t).adj.shift z) (k.2 t z α a)⟩

variable (C) in
theorem leading (w : Within χ ψ) (h : IsOpenProfile ψ) : ∃ δ > 0, ∀ {F G : Factor C}, Disjoint F.sites G.sites → ∀ {z α φ₁ φ₂}, Thin δ z α →
    IsProfile φ₁ → IsProfile φ₂ → G.Γ (F.K ψ) ⊓ F.K φ₁ ⊓ G.K φ₂ ≤ F.K (φ₁ + α) ⊔ G.K (φ₂ + Z.shift z (Z.adj χ)) :=
  (leading_shift C w h).imp fun _ k => ⟨k.1, fun d _ _ _ _ a p q => by simpa only [shift_one] using k.2 d 1 a p q⟩

end GaussianFoundations.Rules.Factor
end

-- CurveSquare/Volume.lean
section
noncomputable section
namespace GaussianFoundations.Rules
end GaussianFoundations.Rules
section
open GaussianFoundations GaussianFoundations.Rules
open Filter Topology MeasureTheory GaussianFoundations.Flow
variable {L : Lin} [World L] {Z : Flow} {C : Square L Z} {B X : L.Sub Unit} {φ ψ : Z → ℝ} {a a' b b' c v v' w w' ε : ℝ}

namespace GaussianFoundations.Rules.Factor
end GaussianFoundations.Rules.Factor
section
open GaussianFoundations GaussianFoundations.Rules GaussianFoundations.Rules.Factor
variable (F : Factor C) {G : Factor C}

theorem GaussianFoundations.Rules.Factor.h0_swap (d : Disjoint F.sites G.sites) (h : IsOpenProfile ψ) (l : w ≤ F.width) (l' : w' ≤ G.width) (B J)
    (o : F.Off B := by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) (o' : On G.sitesᶜ B := by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) :
    F.width * h0 ⊥ (F.Γ B ⊓ F.van J ⊓ F.K ψ ⊓ F.T w) w' = G.width * h0 ⊥ (B ⊓ (G.K (Z.adj ψ) ⊓ G.T w')) (w - C.degree J) := by
  rw [← F.rk_sections (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) l, ← G.rk_Γ_T (F.Γ B ⊓ F.van J ⊓ F.K ψ ⊓ F.T w) l', mul_left_comm]
  simp only [Γ_inf, symm d h, G.Γ_eq (F.Γ B), G.Γ_eq (F.van J), G.Γ_eq (F.T w), F.Γ_eq (G.T w')]
  congr 3; ac_rfl

variable [C.Wide]

theorem GaussianFoundations.Rules.Factor.h0_K_T (h : IsOpenProfile ψ) (l : w ≤ F.width) (w' : ℝ) : F.width * h0 ⊥ (F.K ψ ⊓ F.T w) w' = C.V ψ w w' := by
  have e : ∃ F : Factor C, w ≤ F.width := ⟨F, l⟩
  obtain ⟨G, l', d⟩ := C.exists_factor (F.countable.union e.choose.countable) w'
  rw [Set.disjoint_union_left] at d
  simpa [Square.V, e] using (F.h0_swap d.1 h l l' ⊤ 0).trans (e.choose.h0_swap d.2 h e.choose_spec l' ⊤ 0).symm

theorem GaussianFoundations.Rules.Factor.h0_K (h : IsOpenProfile ψ) (w' : ℝ) : F.width * h0 ⊥ (F.K ψ) w' = C.V ψ F.width w' := by simpa using F.h0_K_T h le_rfl w'

theorem GaussianFoundations.Rules.Square.V_adj (h : IsOpenProfile ψ) (w w' : ℝ) : C.V (Z.adj ψ) w' w = C.V ψ w w' := by
  obtain ⟨F, l, -⟩ := C.exists_factor Set.countable_empty w
  obtain ⟨G, l', d⟩ := C.exists_factor F.countable w'
  simpa [F.h0_K_T h l, G.h0_K_T h.adj l'] using (F.h0_swap d h l l' ⊤ 0).symm

theorem GaussianFoundations.Rules.Factor.h0_van_K (J) (h : IsOpenProfile ψ) (l : w ≤ F.width) (w' : ℝ) :
    F.width * h0 ⊥ (F.van J ⊓ F.K ψ ⊓ F.T w) w' = C.V ψ (w - C.degree J) w' := by
  obtain ⟨G, l', d⟩ := C.exists_factor F.countable w'
  simpa [G.h0_K_T h.adj l', C.V_adj h] using F.h0_swap d h l l' ⊤ J

theorem GaussianFoundations.Rules.Factor.rk_D (d : Disjoint F.sites G.sites) (h : IsOpenProfile ψ) (l : w ≤ F.width) (l' : w' ≤ G.width) :
    F.width * G.width * rk (G.Γ (F.K ψ) ⊓ F.T w ⊓ G.T w') = C.V ψ w w' := by
  rw [← F.h0_K_T h l, ← G.rk_Γ_T (F.K ψ ⊓ F.T w) l', Γ_inf, G.Γ_eq (F.T w), mul_assoc]

theorem GaussianFoundations.Rules.Factor.h0_Γ_K (J) (h : IsOpenProfile ψ) (k : Bdl B) (fin : ∀ G : Factor C, Bdl (G.K (Z.adj ψ))) (l : w ≤ F.width) (w' : ℝ) (o : F.Off B := by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) :
    F.width * h0 ⊥ (F.Γ B ⊓ F.van J ⊓ F.K ψ ⊓ F.T w) w' = ∫ x, C.V ψ (x + (w - C.degree J)) w' ∂slopes ⊥ B := by
  obtain ⟨S, c, s⟩ := exists_on B
  obtain ⟨G, l', d⟩ := C.exists_factor (F.countable.union c) w'
  rw [Set.disjoint_union_left] at d
  have := On.compl s d.2.symm
  rw [F.h0_swap d.1 h l l' B J, (adds_sub_sub (Q := G.K (Z.adj ψ) ⊓ G.T w') k (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) G.indep').h0_eq, ← integral_const_mul]
  simp only [G.h0_K_T h.adj l', C.V_adj h]

end

variable [C.Wide]

namespace GaussianFoundations.Rules.Square
end GaussianFoundations.Rules.Square
section
open GaussianFoundations GaussianFoundations.Rules GaussianFoundations.Rules.Square

theorem GaussianFoundations.Rules.Square.exists_wide (C : Square L Z) [C.Wide] (w : ℝ) : ∃ F : Factor C, w ≤ F.width := (C.exists_factor Set.countable_empty w).imp fun _ h => h.1

theorem GaussianFoundations.Rules.Square.V_nonneg (h : IsOpenProfile ψ) (w w' : ℝ) : 0 ≤ C.V ψ w w' := by
  obtain ⟨F, l⟩ := C.exists_wide w
  exact F.h0_K_T h l w' ▸ mul_nonneg F.width_pos.le (by simp)

theorem GaussianFoundations.Rules.Square.V_mono (h : IsOpenProfile φ) (h' : IsOpenProfile ψ) (k : φ ≤ ψ) (l : v ≤ w) (l' : v' ≤ w') : C.V ψ v v' ≤ C.V φ w w' := by
  obtain ⟨F, m⟩ := C.exists_wide w
  rw [← F.h0_K_T h m, ← F.h0_K_T h' (l.trans m)]
  exact mul_le_mul_of_nonneg_left (h0_bot_mono (inf_le_inf (F.K_anti h.profile h'.profile k) (F.T_mono l)) l') F.width_pos.le

theorem GaussianFoundations.Rules.Square.V_le_add (h : IsOpenProfile ψ) (w : ℝ) (l : v' ≤ w') : C.V ψ w w' ≤ C.V ψ w v' + max (w - mass ψ) 0 * (w' - v') := by
  obtain ⟨F, m⟩ := C.exists_wide w
  rw [← F.h0_K_T h m, ← F.h0_K_T h m, ← F.rk_K_T h.profile m]; nlinarith [F.width_pos, h0_le_add' (F.K ψ ⊓ F.T w) l]

theorem GaussianFoundations.Rules.Square.V_of_le_mass (h : IsOpenProfile ψ) (l : w ≤ mass ψ) (w' : ℝ) : C.V ψ w w' = 0 := by
  obtain ⟨F, m⟩ := C.exists_wide w
  simp [← F.h0_K_T h m, F.K_inf_T_eq_bot h.profile m l]

theorem GaussianFoundations.Rules.Square.V_of_le_comass (h : IsOpenProfile ψ) (w : ℝ) (l : w' ≤ comass ψ) : C.V ψ w w' = 0 := by rw [← V_adj h, V_of_le_mass h.adj (by simpa)]

theorem GaussianFoundations.Rules.Square.V_le (h : IsOpenProfile ψ) (w w' : ℝ) : C.V ψ w w' ≤ max (w - mass ψ) 0 * max (w' - comass ψ) 0 := by
  obtain l | l := le_total w' (comass ψ)
  · rw [V_of_le_comass h w l]; positivity
  · simpa [V_of_le_comass h w le_rfl, l] using C.V_le_add h w l

theorem GaussianFoundations.Rules.Square.defect_nonneg (h : IsOpenProfile ψ) (p : 0 ≤ a) (p' : 0 ≤ a') : 0 ≤ C.defect ψ a a' := sub_nonneg.2 ((V_le h ..).trans (by simp [p, p']))
theorem GaussianFoundations.Rules.Square.defect_adj (h : IsOpenProfile ψ) (a a' : ℝ) : C.defect (Z.adj ψ) a' a = C.defect ψ a a' := by simp [defect, V_adj h, mul_comm]

theorem GaussianFoundations.Rules.Square.defect_mono (h : IsOpenProfile ψ) (p : 0 ≤ a) (p' : 0 ≤ a') (l : a ≤ b) (l' : a' ≤ b') : C.defect ψ a a' ≤ C.defect ψ b b' := by
  have k {ψ a a' b'} (h : IsOpenProfile ψ) (p : 0 ≤ a) (l : a' ≤ b') : C.defect ψ a a' ≤ C.defect ψ a b' := by
    have := C.V_le_add h (mass ψ + a) (add_le_add_right l (comass ψ))
    rw [add_sub_cancel_left, max_eq_left p] at this; unfold defect; linarith
  exact (k h p l').trans (by simpa only [defect_adj h] using k h.adj (p'.trans l') l)

omit [C.Wide] in
theorem GaussianFoundations.Rules.Square.Fin.profile (h : C.Fin ψ) : IsProfile ψ := h.1.profile

omit [C.Wide] in
theorem GaussianFoundations.Rules.Square.Fin.defect_le (h : C.Fin ψ) (p : 0 ≤ a) (p' : 0 ≤ a') : C.defect ψ a a' ≤ C.E ψ :=
  le_csSup (h.2.imp fun _ => Set.forall_mem_image2.2) (Set.mem_image2_of_mem p p')

omit [C.Wide] in
theorem GaussianFoundations.Rules.Square.E_le (k : ∀ a ≥ 0, ∀ a' ≥ 0, C.defect ψ a a' ≤ c) : C.E ψ ≤ c := csSup_le (by simp) (Set.forall_mem_image2.2 k)

omit [C.Wide] in
theorem GaussianFoundations.Rules.Square.fin_of_defect (h : IsOpenProfile ψ) (k : ∀ a ≥ 0, ∀ a' ≥ 0, C.defect ψ a a' ≤ c) : C.Fin ψ ∧ C.E ψ ≤ c := ⟨⟨h, c, k⟩, E_le k⟩

theorem GaussianFoundations.Rules.Square.Fin.nonneg (h : C.Fin ψ) : 0 ≤ C.E ψ := (defect_nonneg h.1 le_rfl le_rfl).trans (h.defect_le le_rfl le_rfl)

theorem GaussianFoundations.Rules.Square.Fin.le_V (h : C.Fin ψ) (l : mass ψ ≤ w) (l' : comass ψ ≤ w') : (w - mass ψ) * (w' - comass ψ) - C.E ψ ≤ C.V ψ w w' :=
  sub_le_comm.1 (by simpa only [defect, add_sub_cancel] using h.defect_le (sub_nonneg.2 l) (sub_nonneg.2 l'))

theorem GaussianFoundations.Rules.Square.E_adj (h : IsOpenProfile ψ) : C.E (Z.adj ψ) = C.E ψ := by rw [E, Set.image2_swap]; simp only [defect_adj h]; rfl
theorem GaussianFoundations.Rules.Square.Fin.adj (h : C.Fin ψ) : C.Fin (Z.adj ψ) := ⟨h.1.adj, _, fun _ p _ p' => (defect_adj h.1 ..).trans_le (h.defect_le p' p)⟩

theorem GaussianFoundations.Rules.Square.exists_V_le (h : IsOpenProfile ψ) (w w' : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ φ v v', IsOpenProfile φ → mass (φ ⊔ ψ) - mass φ ≤ δ → v ≤ w + δ → v' ≤ w' + δ → C.V φ v v' ≤ C.V ψ w w' + ε := by
  obtain ⟨F, l⟩ := C.exists_wide (w + 1)
  have k := F.width_pos
  obtain ⟨b, hb⟩ := exists_hp_le (F.K ψ ⊓ F.T w) w' (div_pos (half_pos hε) k)
  obtain ⟨δ, p, small⟩ := exists_pos_mul_lt (half_pos hε) (2 * |b| + F.width)
  refine ⟨min δ 1, by positivity, fun φ v v' o m hv hv' => ?_⟩
  have m₁ := min_le_left δ 1; have m₂ := min_le_right δ 1; have m₀ : 0 < min δ 1 := by positivity
  generalize min δ 1 = d at *
  refine (V_mono o o le_rfl hv hv').trans ?_
  rw [← F.h0_K_T o (by linarith), ← F.h0_K_T h (by linarith)]
  have t : F.width * exc (F.T (w + d)) (F.T w) ≤ d := by
    rw [excess_of_ge₂ (F.T_mono (by linarith)), mul_sub, F.rk_T (by linarith), F.rk_T (by linarith)]; grind
  set A := F.K φ ⊓ F.T (w + d)
  have e : F.width * exc A (F.K ψ ⊓ F.T w) ≤ 2 * δ := by nlinarith [excess_inf_inf (F.K φ) (F.T (w + d)) (F.K ψ) (F.T w), F.width_mul_excess_kernel_le o.profile h.profile]
  have : h0 ⊥ A (w' + d) ≤ h0 ⊥ (F.K ψ ⊓ F.T w) w' + ε / 2 / F.width + |b| * exc A (F.K ψ ⊓ F.T w) + δ := by
    linarith [h0_le_add' A (le_add_of_nonneg_right m₀.le : w' ≤ w' + d), h0_le_hp b A w', hp_le_hp_add_mul_exc b A (F.K ψ ⊓ F.T w) w',
      mul_le_mul_of_nonneg_left (rk_le_one A) m₀.le]
  linarith [mul_le_mul_of_nonneg_left this k.le, mul_div_cancel₀ (ε / 2) k.ne', mul_le_mul_of_nonneg_left e (abs_nonneg b)]

theorem GaussianFoundations.Rules.Square.exists_elementary_V (h : IsOpenProfile ψ) (w w' : ℝ) (hε : 0 < ε) : ∃ χ, C.Elementary χ ∧ Within χ ψ ∧ C.V χ w w' ≤ C.V ψ w w' + ε := by
  obtain ⟨δ, p, k⟩ := C.exists_V_le h w w' hε
  obtain ⟨φ, i, m, -⟩ := h.exists_within p
  obtain ⟨χ, e, i₁, i₂⟩ := C.exists_elementary i h
  refine ⟨χ, e, i₂, k _ _ _ e.isOpen ?_ (by linarith) (by linarith)⟩
  rw [sup_eq_right.2 (i₂.le h)]; linarith [mass_mono i.1 i₂.1 (i₁.le i₂.isOpen)]

end

namespace GaussianFoundations.Rules.Factor
end GaussianFoundations.Rules.Factor
section
open GaussianFoundations GaussianFoundations.Rules GaussianFoundations.Rules.Factor
variable (F : Factor C)

theorem GaussianFoundations.Rules.Factor.h0_K_comass (h : IsOpenProfile ψ) : h0 ⊥ (F.K ψ) (comass ψ) = 0 := by
  simpa [C.V_of_le_comass h _ le_rfl, F.width_pos.ne'] using F.h0_K h (comass ψ)

theorem GaussianFoundations.Rules.Factor.comass_mul_le (h : IsOpenProfile ψ) (k : Bdl X) (l : X ≤ F.K ψ) : comass ψ * rk X ≤ ht X := by
  linarith [le_h0_bot k l (comass ψ), F.h0_K_comass h]

theorem GaussianFoundations.Rules.Factor.ht_van_K (J) (h : IsOpenProfile ψ) (l : w ≤ F.width) (k : Bdl (F.K ψ ⊓ F.T (w - C.degree J))) :
    Bdl (F.van J ⊓ F.K ψ ⊓ F.T w) ∧ ht (F.van J ⊓ F.K ψ ⊓ F.T w) = ht (F.K ψ ⊓ F.T (w - C.degree J)) := by
  have l' := (sub_le_self w (C.degree_nonneg J)).trans l
  refine one_mul (ht (F.K ψ ⊓ _)) ▸ ht_of_h0 k (mul_left_cancel₀ F.width_pos.ne' ?_) fun v => mul_left_cancel₀ F.width_pos.ne' ?_
  · rw [one_mul, F.rk_van_K J h.profile l, F.rk_K_T h.profile l']
  · rw [one_mul, F.h0_van_K J h l, F.h0_K_T h l']

section
variable (h : IsOpenProfile ψ) (p : 0 ≤ a) (l : mass ψ + a ≤ F.width)
include h p l

omit [C.Wide] in
theorem GaussianFoundations.Rules.Factor.rk_excess : F.width * rk (F.K ψ ⊓ F.T (mass ψ + a)) = a := by simp [F.rk_K_T h.profile l, p]

theorem GaussianFoundations.Rules.Factor.defect_eq (a' : ℝ) : C.defect ψ a a' =
    F.width * ht (F.K ψ ⊓ F.T (mass ψ + a)) - a * comass ψ - F.width * h1 ⊥ (F.K ψ ⊓ F.T (mass ψ + a)) (comass ψ + a') := by
  have := h0_sub_h1 ⊥ (F.K ψ ⊓ F.T (mass ψ + a)) (comass ψ + a')
  rw [ht_bot, rk_bot] at this; rw [Square.defect, ← F.h0_K_T h l]
  linear_combination -F.width * this - (comass ψ + a') * F.rk_excess h p l

theorem GaussianFoundations.Rules.Factor.tendsto_defect (k : Bdl (F.K ψ ⊓ F.T (mass ψ + a))) :
    Tendsto (C.defect ψ a) atTop (𝓝 (F.width * ht (F.K ψ ⊓ F.T (mass ψ + a)) - a * comass ψ)) := by
  rw [funext (F.defect_eq h p l)]
  convert (((tendsto_h1 (isSubbundlePair_bot k)).comp (tendsto_atTop_add_const_left _ (comass ψ) tendsto_id)).const_mul F.width).const_sub _ using 2
  exacts [rfl, by simp]

theorem GaussianFoundations.Rules.Factor.defect_le_ht (k : Bdl (F.K ψ ⊓ F.T (mass ψ + a))) (a' : ℝ) : C.defect ψ a a' ≤ F.width * ht (F.K ψ ⊓ F.T (mass ψ + a)) - a * comass ψ :=
  (F.defect_eq h p l a').trans_le (sub_le_self _ (mul_nonneg F.width_pos.le (h1_nonneg (isSubbundlePair_bot k) _)))

theorem GaussianFoundations.Rules.Factor.subbundle_of_defect_le (k : ∀ a' ≥ 0, C.defect ψ a a' ≤ c) :
    Bdl (F.K ψ ⊓ F.T (mass ψ + a)) ∧ F.width * ht (F.K ψ ⊓ F.T (mass ψ + a)) ≤ a * comass ψ + c := by
  rw [← le_div_iff₀' F.width_pos]
  refine subbundle_of_h0_bound ((eventually_ge_atTop (comass ψ)).mono fun w m => le_of_mul_le_mul_left ?_ F.width_pos)
  have := k _ (sub_nonneg.2 m)
  rw [Square.defect, add_sub_cancel] at this
  rw [F.h0_K_T h l, mul_sub, mul_div_cancel₀ _ F.width_pos.ne', mul_left_comm, F.rk_excess h p l]; linarith

end

theorem GaussianFoundations.Rules.Factor.bundle_kernel_inf_truncation (h : C.Fin ψ) (l : w ≤ F.width) : Bdl (F.K ψ ⊓ F.T w) ∧ F.width * ht (F.K ψ ⊓ F.T w) ≤ max (w - mass ψ) 0 * comass ψ + C.E ψ := by
  obtain m | m := le_total w (mass ψ)
  · simp [F.K_inf_T_eq_bot h.profile l m, m, h.nonneg]
  · simpa [m] using F.subbundle_of_defect_le h.1 (sub_nonneg.2 m) (by simpa) fun _ => h.defect_le (sub_nonneg.2 m)

theorem GaussianFoundations.Rules.Factor.bundle_kernel_of_finite (h : C.Fin ψ) : Bdl (F.K ψ) := by simpa using (F.bundle_kernel_inf_truncation h le_rfl).1

theorem GaussianFoundations.Rules.Factor.defect_le_ht_K (h : IsOpenProfile ψ) (k : Bdl (F.K ψ)) (p : 0 ≤ a) (p' : 0 ≤ a') (l : mass ψ + a ≤ F.width) :
    C.defect ψ a a' ≤ F.width * ht (F.K ψ) - (F.width - mass ψ) * comass ψ :=
  (C.defect_mono h p p' (le_sub_iff_add_le'.2 l) le_rfl).trans
    (by simpa using F.defect_le_ht (a := F.width - mass ψ) h (by linarith) (by simp) (by simpa) a')

end

namespace GaussianFoundations.Rules.Square
end GaussianFoundations.Rules.Square
section
open GaussianFoundations GaussianFoundations.Rules GaussianFoundations.Rules.Square

theorem GaussianFoundations.Rules.Square.Fin.lattice (h : C.Fin φ) (h' : C.Fin ψ) : C.Fin (φ ⊔ ψ) ∧ C.Fin (φ ⊓ ψ) ∧
    (C.E (φ ⊔ ψ) - mass (φ ⊔ ψ) * comass (φ ⊔ ψ)) + (C.E (φ ⊓ ψ) - mass (φ ⊓ ψ) * comass (φ ⊓ ψ)) ≤
      (C.E φ - mass φ * comass φ) + (C.E ψ - mass ψ * comass ψ) := by
  obtain ⟨c, e⟩ : ∃ c, c = (C.E φ - mass φ * comass φ) + (C.E ψ - mass ψ * comass ψ) + mass (φ ⊔ ψ) * comass (φ ⊔ ψ) + mass (φ ⊓ ψ) * comass (φ ⊓ ψ) := ⟨_, rfl⟩
  have p := h.profile; have q := h'.profile
  have k {a a' b b'} (ha : 0 ≤ a) (ha' : 0 ≤ a') (hb : 0 ≤ b) (hb' : 0 ≤ b') : C.defect (φ ⊔ ψ) a a' + C.defect (φ ⊓ ψ) b b' ≤ c := by
    obtain ⟨F, l⟩ := C.exists_wide (mass (φ ⊔ ψ) + a + b)
    have := mass_mono p (p.sup q) le_sup_left; have := mass_mono q (p.sup q) le_sup_right; have := mass_sup_add_inf p q
    have b₁ := F.bundle_kernel_inf_truncation h le_rfl; have b₂ := F.bundle_kernel_inf_truncation h' le_rfl
    rw [F.T_width, inf_top_eq, max_eq_left (by linarith)] at b₁ b₂
    have s := F.K_sup p q; have i := F.K_inf p q (by linarith)
    linarith [s ▸ F.defect_le_ht_K (h.1.sup h'.1) (s ▸ Bdl.inf b₁.1 b₂.1) ha ha' (by linarith), b₁.2, b₂.2,
      mul_le_mul_of_nonneg_left (ht_sup_add_inf b₁.1 b₂.1) F.width_pos.le,
      i ▸ F.defect_le_ht_K (h.1.inf h'.1) (i ▸ Bdl.sup b₁.1 b₂.1) hb hb' (by linarith), congrArg (F.width * ·) (comass_sup_add_inf p q)]
  have s {b b'} hb hb' := C.fin_of_defect (h.1.sup h'.1) fun _ ha _ ha' => le_sub_iff_add_le.2 (k (b := b) (b' := b') ha ha' hb hb')
  have i := C.fin_of_defect (h.1.inf h'.1) fun _ hb _ hb' => le_sub_comm.1 (s hb hb').2
  exact ⟨(s le_rfl le_rfl).1, i.1, by linarith [i.2]⟩

theorem GaussianFoundations.Rules.Square.fin_bump {h : ℝ} (k : C.Bump ψ) (o : IsOpenProfile ψ) (s : Z.adj ψ = ψ) (p : 0 < h) (u : Z) :
    C.Fin (h • Z.shift u ψ) ∧ C.E (h • Z.shift u ψ) ≤ h ^ 2 * Z.exp u * (C.genus + mass ψ ^ 2) := by
  refine fin_of_defect ((o.shift u).smul p.le) fun a ha a' ha' => ?_
  obtain ⟨F, l⟩ := C.exists_wide (mass (h • Z.shift u ψ) + a)
  have b := F.ht_bump k p F.width_pos.le le_rfl u
  rw [F.T_width, inf_top_eq] at b
  refine (F.defect_le_ht_K ((o.shift u).smul p.le) b.1 ha ha' l).trans ?_
  rw [comass_smul, comass_shift, ← mass_adj, s, mass_smul, mass_shift]; linarith [b.2]

theorem GaussianFoundations.Rules.Square.Elementary.fin (e : C.Elementary ψ) : C.Fin ψ := by
  induction e with
  | zero =>
    refine ⟨.zero, 0, fun a p a' p' => ?_⟩
    obtain ⟨F, l⟩ := C.exists_wide a
    simpa using F.defect_le_ht_K .zero (by simp) p p' (by simpa)
  | bump u k p c s h => exact (fin_bump k (.of_continuous p c) s h u).1
  | sup _ _ h h' => exact (h.lattice h').1

theorem GaussianFoundations.Rules.Square.Fin.zero : C.Fin 0 := Elementary.zero.fin

end
end
end
end

-- CurveSquare/Jets.lean
section
noncomputable section
namespace GaussianFoundations.Rules
open Filter Topology MeasureTheory GaussianFoundations.Flow
variable {L : Lin} [World L] {Z : Flow} {C : Square L Z} {A X Y Q : L.Sub Unit} {α φ ψ : Z → ℝ} {c h t w w' δ ε : ℝ}

theorem inf_sup_indep (i : Indep X Q) (j : Indep Y Q) : X ⊓ Y ⊔ Q = (X ⊔ Q) ⊓ (Y ⊔ Q) := by simpa using inf_sup_pow i j

namespace Square
variable (C)

structure Diagonal (δ : ℝ) (α : Z → ℝ) : Prop where
  thin : Thin δ 1 α
  fin : C.Fin α
  continuous : Continuous α
  adj : Z.adj α = α
  pos : 0 < α 1
  E_le : C.E α ≤ δ * mass α

def thin : Filter (Z → ℝ) := ⨅ δ > 0, 𝓟 {α | C.Diagonal δ α}

variable {C}

theorem Diagonal.mass_pos (d : C.Diagonal δ α) : 0 < mass α := Rules.mass_pos d.1.1 d.continuous d.pos
theorem Diagonal.comass (d : C.Diagonal δ α) : comass α = mass α := by rw [← mass_adj, d.adj]
theorem Diagonal.mono (d : C.Diagonal δ α) (l : δ ≤ ε) : C.Diagonal ε α :=
  { d with thin := d.thin.mono l, E_le := d.E_le.trans (mul_le_mul_of_nonneg_right l d.mass_pos.le) }

variable (C)

theorem hasBasis_thin : C.thin.HasBasis (0 < ·) fun δ => {α | C.Diagonal δ α} :=
  hasBasis_biInf_principal' (fun a p b q => ⟨min a b, lt_min p q, fun _ d => Diagonal.mono d (min_le_left ..),
    fun _ d => Diagonal.mono d (min_le_right ..)⟩) ⟨1, one_pos⟩

theorem eventually_diagonal (p : 0 < δ) : ∀ᶠ α in C.thin, C.Diagonal δ α := C.hasBasis_thin.mem_of_mem p

theorem eventually_mass_le (p : 0 < ε) : ∀ᶠ α in C.thin, mass α ≤ ε :=
  (Thin.mass_le Z p).elim fun _ h => (C.eventually_diagonal h.1).mono fun α d => h.2 1 α d.1

theorem on_tr {S} (a : C.Alg A) (o : On S A) (u : Z) : On S (C.tr u A) :=
  Exists.imp (fun _ k => ⟨k.1, k.2.1, fun g hg => by rw [← C.tr_perm u g a, k.2.2 g hg]⟩) o

variable [C.Wide]

theorem exists_diagonal (p : 0 < δ) : ∃ ψ, ∀ᶠ h : ℝ in 𝓝[>] 0, C.Diagonal δ (h • ψ) := by
  obtain ⟨ψ, b, pr, co, s, one, near⟩ := C.exists_bump p
  have o := IsOpenProfile.of_continuous pr co
  obtain ⟨m, hm⟩ := o.bdd
  have k (c : ℝ) {e : ℝ} (p : 0 < e) : ∀ᶠ h in 𝓝[>] 0, h * c ≤ e :=
    nhdsWithin_le_nhds (((continuous_mul_const c).tendsto' 0 0 (zero_mul c)).eventually_le_const p)
  use ψ
  filter_upwards [self_mem_nhdsWithin, k m p, k (C.genus + mass ψ ^ 2) (mul_pos p (mass_pos pr co one))] with h (q : 0 < h) l l'
  have f := fin_bump b o s q 1
  rw [shift_one, exp_one] at f
  exact ⟨⟨pr.smul q.le, fun σ => (mul_le_mul_of_nonneg_left (hm ⟨σ, rfl⟩) q.le).trans l, fun n => near _ (right_ne_zero_of_mul n)⟩, f.1,
    co.const_smul h, by rw [adj_smul, s], mul_pos q one, by rw [mass_smul]; nlinarith [f.2]⟩

theorem frequently_thin (p : 0 < c) : ∃ᶠ α in C.thin, ∃ n : ℕ, n * mass α = c := by
  refine C.hasBasis_thin.frequently_iff.2 fun δ q => ?_
  obtain ⟨ψ, k⟩ := C.exists_diagonal q
  have m : 0 < mass ψ := (k.and self_mem_nhdsWithin).exists.elim fun _ h => pos_of_mul_pos_right (mass_smul (φ := ψ) ▸ h.1.mass_pos) (le_of_lt h.2)
  have t : Tendsto (fun n : ℕ => c / mass ψ / n) atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
    ⟨tendsto_const_div_atTop_nhds_zero_nat _, (eventually_gt_atTop 0).mono fun n _ => Set.mem_Ioi.2 (by positivity)⟩
  obtain ⟨n, d, _⟩ := ((t.eventually k).and (eventually_gt_atTop 0)).exists
  exact ⟨_, d, n, by rw [mass_smul]; field_simp⟩

instance : C.thin.NeBot := (frequently_true_iff_neBot _).1 ((C.frequently_thin one_pos).mono fun _ _ => trivial)

theorem exists_within_comass (p : 0 < w) (l : w' < w) :
    ∃ χ ψ, C.Fin ψ ∧ Within χ ψ ∧ w' < comass χ ∧ comass ψ < w := by
  obtain ⟨b, -, pr, co, s, one, -⟩ := C.exists_bump one_pos
  obtain ⟨c, l, l'⟩ := exists_between (max_lt p l)
  rw [max_lt_iff] at l
  have m := mass_pos pr co one
  have o := (IsOpenProfile.of_continuous pr co).smul (div_pos l.1 m).le
  have e : comass ((c / mass b) • b) = c := by rw [comass_smul, ← mass_adj, s]; field_simp
  obtain ⟨χ, i, -, k⟩ := o.exists_within (sub_pos.2 l.2)
  obtain ⟨ψ, el, i₁, i₂⟩ := C.exists_elementary i o
  exact ⟨χ, ψ, el.fin, i₁, by linarith, by linarith [comass_mono i₂.1 o.profile (i₂.le o)]⟩

end Square

variable [C.Wide]

namespace Factor
variable (F : Factor C)

omit [C.Wide] in
theorem rk_jets (p : IsProfile α) (m : mass α ≤ w) (l : w ≤ F.width) : rk (F.T w) - rk (F.K α ⊓ F.T w) = mass α / F.width := by
  rw [eq_div_iff F.width_pos.ne', mul_comm, mul_sub, F.rk_T l, F.rk_K_T p l]; simp [m, (mass_nonneg p).trans m]

omit [C.Wide] in
theorem subq_K_inf_T (b : Bdl (F.K α)) (w : ℝ) : IsSubbundlePair (F.K α ⊓ F.T w) (F.T w) := ⟨by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_)), by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_)), inf_le_right⟩

theorem slopesGe_jets (p : 0 < w) (l : w ≤ F.width) (l' : w' < w) :
    ∃ δ > 0, ∀ u α, Thin δ u α → Bdl (F.K α) → SlopesGe 0 (F.K α ⊓ F.T w) (F.T w) (Z.exp u * w') := by
  obtain ⟨χ, ψ, fin, i, lχ, lψ⟩ := C.exists_within_comass p l'
  obtain ⟨δ', q', small⟩ := Thin.mass_le Z (sub_pos.2 lψ)
  obtain ⟨δ, q, lead⟩ := leading C i.adj fin.1.adj
  refine ⟨min δ δ', by positivity, fun u α thin b => ?_⟩
  replace small := small u α (thin.mono (min_le_right ..))
  have s := F.subq_K_inf_T b w
  have s' := subquotient_step_right s (Z.exp u * w'); have le := le_step s (Z.exp u * w'); have low := slopesLe_step s (Z.exp u * w')
  have o := on_step (S := F.sites) s (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) (Z.exp u * w')
  rw [← step_eq_right s]
  generalize step (F.K α ⊓ F.T w) (F.T w) (Z.exp u * w') = X at *
  refine F.eq_of_le s'.3 (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨G, wide, d⟩ := C.exists_factor F.countable (max (mass ψ) ((mass α * mass ψ + C.E ψ) / ε))
  rw [max_le_iff, div_le_iff₀ hε] at wide
  obtain ⟨D, e⟩ : ∃ D, D = F.Γ (G.K ψ) ⊓ F.T w := ⟨_, rfl⟩
  have n : Neutral D := by rw [e]; (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))
  have k : D ≤ X ⊔ G.K (Z.shift u χ) := by
    have := lead d (thin.mono (min_le_left ..)) .zero .zero
    simp only [K_zero, inf_top_eq, zero_add, adj_adj, ← symm d.symm fin.1] at this
    grw [← le, inf_sup_indep F.indep F.indep, e]; order
  replace k := SmoothingHypothesisPrice.h0_le C.prices s' F.indep F.indep le_sup_left (sup_le s'.3 (e.trans_le inf_le_right)) (sup_le le_sup_left k)
    (-(Z.exp u * w')) (comass (Z.shift u χ))
  rw [low.h0_eq s' (by simp), G.h0_K_comass (i.isOpen.shift u), comass_shift] at k
  replace k := (le_h0' (Bdl.sup s'.1 n.1) le_sup_left le_rfl _).trans k
  replace k : D ≤ X := sup_eq_left.1 (eq_of_le_of_rk_le le_sup_left (by
    nlinarith [ht_sup_neutral s'.1 n, mul_lt_mul_of_pos_left lχ (Z.exp_pos u)])).symm
  replace k := mul_le_mul_of_nonneg_left (excess_mono₃ k (le_refl (F.K α ⊓ F.T w))) F.width_pos.le
  rw [excess_of_ge₂ le, excess_eq_rank_sub_rank_inf₂, e, ← inf_inf_distrib_right, mul_sub, F.rk_Γ_T (G.K ψ) l, F.rk_Γ_K (G.K ψ) thin.1 l] at k
  have h₁ := fin.le_V wide.1 lψ.le
  have h₂ := C.V_le fin.1 G.width (w - mass α)
  rw [max_eq_left (by linarith [wide.1]), max_eq_left (by linarith)] at h₂
  rw [← G.h0_K fin.1] at h₁ h₂
  have r := (eq_div_iff F.width_pos.ne').1 (F.rk_jets thin.1 (by linarith [comass_nonneg fin.profile]) l)
  have : mass α - ε ≤ h0 ⊥ (G.K ψ) w - h0 ⊥ (G.K ψ) (w - mass α) := le_of_mul_le_mul_left (by linarith [wide.2]) G.width_pos
  linarith

theorem jets_shift (p : 0 < w) (l : w ≤ F.width) (hε : 0 < ε) (u : Z) : ∃ δ > 0, ∀ α, Thin δ u α → C.Fin α → comass α ≤ Z.exp u * mass α →
    C.E α ≤ δ * mass α → mass α ≤ w ∧ SlopesGe 0 (F.K α ⊓ F.T w) (F.T w) (Z.exp u * w - ε) ∧
      h0 (F.K α ⊓ F.T w) (F.T w) (-(Z.exp u * w)) ≤ ε * (mass α / F.width) := by
  have e := Z.exp_pos u
  obtain ⟨δ, q, k⟩ := F.slopesGe_jets p l (sub_lt_self w (div_pos (half_pos hε) e))
  obtain ⟨δ', q', small⟩ := Thin.mass_le Z p
  refine ⟨min (min δ δ') (ε / 2), by positivity, fun α thin fin co en => ?_⟩
  have s := F.subq_K_inf_T (F.bundle_kernel_of_finite fin) w
  replace small := small u α (thin.mono (by simp))
  replace k := k u α (thin.mono (by simp)) (F.bundle_kernel_of_finite fin)
  rw [mul_sub, mul_div_cancel₀ _ e.ne'] at k
  refine ⟨small, k.mono (by linarith), (h0_mono s (by linarith : _ ≤ -(Z.exp u * w - ε / 2))).trans ?_⟩
  have b := (F.bundle_kernel_inf_truncation fin l).2
  have m := mass_nonneg thin.1
  grw [min_le_right] at en
  rw [max_eq_left (by linarith)] at b
  rw [k.h0_eq s (by simp), F.rk_jets thin.1 small l, ht_T, ← mul_le_mul_iff_right₀ F.width_pos, mul_add, mul_left_comm, mul_left_comm _ ε,
    mul_div_cancel₀ _ F.width_pos.ne']
  nlinarith [comass_nonneg thin.1]

theorem jets (p : 0 < w) (l : w ≤ F.width) (hε : 0 < ε) : ∀ᶠ α in C.thin, mass α ≤ w ∧ SlopesGe 0 (F.K α ⊓ F.T w) (F.T w) (w - ε) ∧
    h0 (F.K α ⊓ F.T w) (F.T w) (-w) ≤ ε * (mass α / F.width) :=
  (F.jets_shift p l hε 1).elim fun _ k => (C.eventually_diagonal k.1).mono fun α d => by
    simpa using k.2 α d.thin d.fin (by simp [d.comass]) d.E_le

omit [C.Wide] in
theorem excess_jets_le₃ (N) (o : On F.sitesᶜ A := by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) : exc (F.K α ⊓ F.T w ⊔ N ⊓ F.T w) (F.K α ⊓ F.T w ⊔ A) ≤ exc N (F.K α ⊔ A) := by
  refine (excess_sup_le₂ ..).trans ?_
  rw [excess_eq_zero₂.2 le_sup_left, zero_add, inf_sup_indep F.indep F.indep]
  exact (excess_inf_inf ..).trans (by simp [excess_eq_zero₂.2 le_sup_left])

end Factor

namespace Square

theorem h0_tr (a : C.Alg A) (u : Z) (w : ℝ) : h0 ⊥ (C.tr u A) (Z.exp u * w) = Z.exp u * h0 ⊥ A w := by
  suffices k : ∀ {A : L.Sub Unit}, C.Alg A → ∀ u w, Z.exp u * h0 ⊥ A w ≤ h0 ⊥ (C.tr u A) (Z.exp u * w) from
    le_antisymm (by simpa [C.tr_tr _ _ a, C.tr_one a, (Z.exp_pos u).ne', inv_mul_le_iff₀ (Z.exp_pos u)] using k (C.alg_tr u a) u⁻¹ (Z.exp u * w)) (k a u w)
  clear! A u w
  intro A a u w
  obtain p | p := le_or_gt w 0
  · simp [h0_of_nonpos A p]
  have e := Z.exp_pos u
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨ε, hε, final⟩ := exists_pos_mul_lt hη (3 + Z.exp u)
  obtain ⟨S, c, o⟩ := exists_on A
  obtain ⟨F, l, d⟩ := C.exists_factor c w
  replace o := On.compl o d.symm
  have o' := C.on_tr a o u
  have k := F.width_pos
  obtain ⟨b, hb, near⟩ := SmoothingHypothesisPrice.near C.prices (C.tr u A) (Z.exp u * w) hε
  obtain ⟨δ₁, p₁, values⟩ := F.values a o (ε / F.width / b) (by positivity)
  obtain ⟨δ₂, p₂, jets⟩ := F.jets_shift p l hε u
  obtain ⟨δ₃, p₃, small⟩ := Thin.mass_le Z hε
  obtain ⟨α, thin, fin, co, m, en⟩ : ∃ α, Thin (min δ₁ (min δ₂ δ₃)) u α ∧ C.Fin α ∧ comass α = Z.exp u * mass α ∧ 0 < mass α ∧ C.E α ≤ δ₂ * mass α := by
    have p : 0 < min δ₁ (min δ₂ δ₃) := by positivity
    obtain ⟨ψ, b, pr, co, s, one, near⟩ := C.exists_bump p
    have o := IsOpenProfile.of_continuous pr co
    obtain ⟨M, hM⟩ := o.bdd
    have m := mass_pos pr co one
    have k (c : ℝ) {e : ℝ} (p : 0 < e) : ∀ᶠ h in 𝓝 0, h * c ≤ e := ((continuous_mul_const c).tendsto' 0 0 (zero_mul c)).eventually_le_const p
    obtain ⟨h, q, l, l'⟩ := ((k M p).and (k (Z.exp u * (C.genus + mass ψ ^ 2)) (mul_pos p₂ m))).exists_gt
    have f := fin_bump b o s q u
    refine ⟨h • Z.shift u ψ, ?_, f.1, by rw [comass_smul, comass_shift, ← mass_adj, s]; simp; ring, by simp; positivity, by simp; nlinarith [f.2]⟩
    simpa [shift_smul] using Thin.shift ⟨pr.smul q.le, fun σ => (mul_le_mul_of_nonneg_left (hM ⟨σ, rfl⟩) q.le).trans l, fun n => near _ (right_ne_zero_of_mul n)⟩ u
  obtain ⟨mw, -, jets⟩ := jets α (thin.mono (by simp)) fin co.le en
  replace small := small u α (thin.mono (by simp))
  replace values := values _ ((mul_inv_cancel u ▸ thin.shift u⁻¹).mono (min_le_left ..))
  rw [← (C.tr u).exc_apply_apply (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))), (C.tr u).map_sup (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) a, C.tr_const u (F.const_Γ A), F.tr_K (thin.1.shift _), shift_shift,
    inv_mul_cancel, shift_one, mass_shift] at values
  replace values : b * exc (F.K α ⊓ F.T w ⊔ F.Γ A ⊓ F.T w) (F.K α ⊓ F.T w ⊔ C.tr u A) ≤ ε * (mass α / F.width) := by
    grw [F.excess_jets_le₃ (F.Γ A), values]; apply le_of_eq; field_simp
  have s := F.subq_K_inf_T (F.bundle_kernel_of_finite fin) w
  have n : Neutral (F.Γ A ⊓ F.T w) := by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))
  replace near := (le_h0' (Bdl.sup s.1 n.1) le_sup_left le_rfl _).trans (near s F.indep F.indep le_sup_left (by simp) (-(Z.exp u * w)))
  have low := F.comass_mul_le fin.1 (Bdl.inf s.1 n.1) (by order)
  have r := F.rk_Γ_K A thin.1 l
  rw [inf_inf_distrib_right, inf_comm, mul_comm, ← eq_div_iff k.ne'] at r
  rw [r, co] at low; rw [F.rk_jets thin.1 mw l] at near
  have : Z.exp u * h0 ⊥ A (w - mass α) ≤ h0 ⊥ (C.tr u A) (Z.exp u * w) + 3 * ε :=
    le_of_mul_le_mul_left (by have := ht_sup_add_inf s.1 n.1; linear_combination low + near + values + jets + this + n.2) (div_pos m k)
  have h : h0 ⊥ A w ≤ h0 ⊥ A (w - mass α) + ε := by nlinarith [h0_le_add' A (sub_le_self w m.le), rk_le_one A]
  nlinarith

theorem ht_tr (a : C.Alg A) (b : Bdl A) (u : Z) : Bdl (C.tr u A) ∧ ht (C.tr u A) = Z.exp u * ht A := by
  have e := Z.exp_pos u
  have t : Tendsto (fun w => w * rk (C.tr u A) - h0 ⊥ (C.tr u A) w) atTop (𝓝 (Z.exp u * ht A)) :=
    (((tendsto_sub_h0 b).comp (tendsto_id.atTop_div_const e)).const_mul _).congr fun w => by
      simp only [Function.comp, id, mul_sub, ← h0_tr a, ← mul_assoc, mul_div_cancel₀ _ e.ne', (C.tr u).rk_eq a]
  have k := (subbundle_of_h0_bound (A := C.tr u A) ((t.eventually_le_const (lt_add_one _)).mono fun _ => sub_le_comm.1)).1
  exact ⟨k, tendsto_nhds_unique (tendsto_sub_h0 k) t⟩

theorem V_shift (o : IsOpenProfile ψ) (u : Z) (w w' : ℝ) : C.V (Z.shift u ψ) w (Z.exp u * w') = Z.exp u * C.V ψ w w' := by
  obtain ⟨F, l⟩ := C.exists_wide w
  rw [← F.h0_K_T o l, ← F.h0_K_T (o.shift u) l, mul_left_comm, ← C.h0_tr (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))), (C.tr u).map_inf (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))), F.tr_K o.profile,
    C.tr_const u (F.const_T w)]

theorem V_smul (o : IsOpenProfile ψ) (p : 0 < t) (w w' : ℝ) : C.V (t • ψ) (t * w) (t * w') = t ^ 2 * C.V ψ w w' := by
  obtain ⟨s, rfl⟩ : ∃ s, Z.exp (Z.real s) = t := ⟨Real.log t, by simp [Real.exp_log p]⟩
  have : Z.adj (Z.shift (Z.real s) (Z.adj (Z.shift (Z.real s) ψ))) = Z.exp (Z.real s) • ψ := by
    rw [adj_shift, adj_adj]; ext σ; simp [pullback, shift, Z.real_comm s σ]
  rw [← this, V_adj ((o.shift _).adj.shift _), V_shift (o.shift _).adj, V_adj (o.shift _), V_shift o]; ring

theorem defect_shift (o : IsOpenProfile ψ) (u : Z) (a a' : ℝ) : C.defect (Z.shift u ψ) a (Z.exp u * a') = Z.exp u * C.defect ψ a a' := by
  simp only [defect, mass_shift, comass_shift, ← mul_add, V_shift o]; ring

theorem defect_smul (o : IsOpenProfile ψ) (p : 0 < t) (a a' : ℝ) : C.defect (t • ψ) (t * a) (t * a') = t ^ 2 * C.defect ψ a a' := by
  simp only [defect, mass_smul, comass_smul, ← mul_add, V_smul o p]; ring

private theorem Fin.scale (f : C.Fin ψ) (o : IsOpenProfile φ) (p : 0 < h) (q : 0 < t) (r : 0 < c) (e : ∀ a a', C.defect φ (h * a) (t * a') = c * C.defect ψ a a') :
    C.Fin φ ∧ C.E φ = c * C.E ψ := by
  have k := fin_of_defect (C := C) (c := c * C.E ψ) o fun a ha a' ha' => by
    rw [← mul_div_cancel₀ a p.ne', ← mul_div_cancel₀ a' q.ne', e]; gcongr; apply f.defect_le <;> positivity
  refine ⟨k.1, k.2.antisymm ((le_div_iff₀' r).1 (E_le fun a ha a' ha' => ?_))⟩
  rw [le_div_iff₀' r, ← e]; apply k.1.defect_le <;> positivity

theorem Fin.shift (f : C.Fin ψ) (u : Z) : C.Fin (Z.shift u ψ) ∧ C.E (Z.shift u ψ) = Z.exp u * C.E ψ :=
  f.scale (f.1.shift u) one_pos (Z.exp_pos u) (Z.exp_pos u) (by simpa using defect_shift f.1 u)

@[simp] theorem E_zero : C.E 0 = 0 := by
  have := (Fin.zero.scale (C := C) .zero two_pos two_pos (pow_pos two_pos 2) (by simpa using C.defect_smul .zero two_pos)).2
  linarith

theorem Fin.smul (f : C.Fin ψ) (p : 0 ≤ t) : C.Fin (t • ψ) ∧ C.E (t • ψ) = t ^ 2 * C.E ψ :=
  p.eq_or_lt.elim (fun e => by simp [← e, Fin.zero]) fun q => f.scale (f.1.smul p) q q (by positivity) (defect_smul f.1 q)

end Square
end GaussianFoundations.Rules
end
end

-- Zeros/Square.lean
section
noncomputable section
namespace GaussianFoundations.Rules.Square
open Filter Topology MeasureTheory
variable {L : Lin} [World L] {Z : Flow} (C : Square L Z)

def cross (A B B' : Z → ℝ) : ℝ :=
  mass B * comass B' + comass B * mass B' - (C.E (A + B + B') - C.E (A + B) - C.E (A + B') + C.E A)

class Spreads : Prop where
  out (F : Factor C) {A B₁ B₂ B' P' P : Z → ℝ} {Y : L.Sub Unit} : C.Fin A → C.Fin B₁ → C.Fin B₂ → C.Fin B' → C.Fin P' → C.Fin P →
    B₁ ⊓ B₂ = 0 → B' ⊓ P = 0 → Fits C.box P' B' B₁ → Fits C.box P P' (Z.adj B₂) → mass (A + B₁ + B₂) < F.width →
    Bdl Y → F.K (A + B₁) ≤ Y → Y ≤ F.K A →
    mass B' * (ht (F.K (A + B₁)) - ht (F.K (A + B₁ + B₂)) - ht Y + ht (Y ⊓ F.K (A + B₂))) ≤ (rk Y - rk (F.K (A + B₁))) * C.cross 0 B' P

variable [C.Wide]

theorem fin_of_tendsto_dominated {A : ℕ → Z → ℝ} {B M : Z → ℝ} {c : ℝ} (b : IsOpenProfile B) (m : HasCompactSupport M)
    (h : ∀ n, C.Fin (A n) ∧ C.E (A n) ≤ c ∧ A n ≤ M) (t : Tendsto (fun n => Z.dist₁ (A n) B) atTop (𝓝 0)) : C.Fin B ∧ C.E B ≤ c := by
  refine fin_of_defect b fun a p a' p' => le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ, q, H⟩ := exists_V_le (C := C) b (mass B + a) (comass B + a') hε
  obtain ⟨k, hk⟩ := (IsCompact.image m Z.continuous_exp).bddAbove
  obtain ⟨n, l, l'⟩ := ((t.eventually (ge_mem_nhds q)).and ((t.const_mul |k|).eventually (ge_mem_nhds (by simpa using q)))).exists
  obtain ⟨f, e, le⟩ := h n
  have d := Flow.dist₁_eq f.profile.integrable b.profile.integrable
  change _ = mass _ - mass _ at d
  have := H (A n) (mass (A n) + a) (comass (A n) + a') f.isOpen
    (by linarith [mass_mono (f.profile.inf b.profile) f.profile inf_le_left])
    (by linarith [mass_mono (f.profile.inf b.profile) b.profile inf_le_right, mass_mono f.profile (f.profile.sup b.profile) le_sup_left]) (by
      suffices comass (A n) - comass B ≤ |k| * Z.dist₁ (A n) B by linarith
      have i := f.profile.integrable_mul Z.continuous_exp; have j := b.profile.integrable_mul Z.continuous_exp
      rw [comass, comass, ← integral_sub i j, Flow.dist₁, ← integral_const_mul]
      refine integral_mono (i.sub j) ((f.profile.integrable.sub b.profile.integrable).abs.const_mul _) fun σ => ?_
      simp only [← mul_sub]
      rcases le_or_gt (A n σ) (B σ) with o | o
      · exact (mul_nonpos_of_nonneg_of_nonpos (Z.exp_pos σ).le (sub_nonpos.2 o)).trans (by positivity)
      · exact mul_le_mul ((hk ⟨σ, subset_tsupport M (((b.profile.nonneg σ).trans_lt o).trans_le (le σ)).ne', rfl⟩).trans (le_abs_self k))
          (le_abs_self _) (sub_pos.2 o).le (abs_nonneg k))
  have g := f.defect_le p p'
  unfold defect at *; linarith

variable [C.Subadditive] [C.Cancels] [C.Composes]

def energy : Zeros.Energy Z where
  Fin := C.Fin
  E := C.E
  profile h := ⟨h.1.1, h.1.2, h.1.3, h.1.4⟩
  nonneg := Fin.nonneg
  smul := Fin.smul
  add := Subadditive.out
  transpose h := ⟨h.adj, E_adj h.1⟩
  shift z h := h.shift z
  lattice := Fin.lattice
  lsc b m := C.fin_of_tendsto_dominated ⟨b.1, b.2, b.3, b.4⟩ m.4
  bump h := by
    obtain ⟨δ, p, s⟩ := Metric.nhds_basis_closedBall.mem_iff.1 h
    obtain ⟨α, d⟩ := (eventually_diagonal (C := C) p).exists
    exact ⟨α, d.fin, d.continuous, d.pos, (closure_minimal (fun _ => d.thin.near) Metric.isClosed_closedBall).trans s⟩
  cancel h _ ε p := (Cancels.out h ε p).imp fun _ h => ⟨h.1, fun R f _ => h.2 R f⟩
  conv := Composes.out

theorem energy_len : C.energy.len = C.cross := rfl

end GaussianFoundations.Rules.Square
end
end

-- Zeros/ExplicitFormula/Mean.lean
section
noncomputable section
namespace GaussianFoundations.Zeros.Formula
open MeasureTheory Filter Topology Set Function
open Complex (I)
variable {Z : Flow} {L : ℕ} {r c : ℝ} {w : ℝ → ℝ} {u : Z → ℝ} {V W : Z → ℂ} {Φ : Z → Z → ℂ}

def mean (w : ℝ → ℝ) (V : Z → ℂ) : ℂ := ∫ z, w (Z.pos z) * V z

theorem mean_const_mul (w) (a : ℂ) (V : Z → ℂ) : mean w (fun z => a * V z) = a * mean w V := by
  simp only [mean, mul_left_comm _ a, integral_const_mul]

namespace IsFlat
variable (h : IsFlat L r w)
include h

theorem isBdd : IsBdd fun z => w (Z.pos z) := .of_continuous (h.1.comp Z.continuous_pos) (hasCompactSupport_comp_pos h.2)

theorem integrable_mul (v : Continuous V) : Integrable fun z => w (Z.pos z) * V z := h.isBdd.integrable_smul v

theorem mean_sub (v : Continuous V) (k : Continuous W) : mean w (fun z => V z - W z) = mean w V - mean w W := by
  simp only [mean, mul_sub, integral_sub (h.integrable_mul v) (h.integrable_mul k)]

theorem mean_sum {ι : Type*} (s : Finset ι) {V : ι → Z → ℂ} (v : ∀ i, Continuous (V i)) :
    mean w (fun z => ∑ i ∈ s, V i z) = ∑ i ∈ s, mean w (V i) := by
  simp only [mean, Finset.mul_sum, integral_finsetSum s fun i _ => h.integrable_mul (v i)]

theorem norm_mean_le (b : ∀ z, ‖V z‖ ≤ c) : ‖mean w V‖ ≤ r * c := by
  rw [← h.integral, ← integral_comp_pos (Z := Z), ← integral_mul_const]
  exact norm_integral_le_of_norm_le (h.isBdd.integrable.mul_const c) (.of_forall fun z => norm_mul_le_of_le (Complex.norm_of_nonneg (h.3 _)).le (b z))

theorem mean_integral (a : IsBdd u) (k : Continuous (uncurry Φ)) :
    Integrable (fun y => u y * mean w (Φ y)) ∧ mean w (fun z => ∫ y, u y * Φ y z) = ∫ y, u y * mean w (Φ y) := by
  have i : Integrable (uncurry fun y z => u y * (w (Z.pos z) * Φ y z)) (volume.prod volume) := by
    simpa [uncurry_def, mul_assoc] using a.integrable_pair h.isBdd k
  simp only [mean, ← integral_const_mul]
  exact ⟨i.integral_prod_left, by rw [integral_integral_swap i]; simp only [mul_left_comm]⟩

end IsFlat

theorem exists_mean (b : ∀ z, ‖V z‖ ≤ c) : ∃ x, Tendsto (mean · V) far (𝓝 x) :=
  ((isCompact_closedBall (0 : ℂ) c).ultrafilter_le_nhds' (far.map (mean · V))
    (far_le ((eventually_flat 0).mono fun _ h => by simpa using h.norm_mean_le b))).imp fun _ h => h.2

theorem mean_translate (v : Continuous V) (b : ∀ z, ‖V z‖ ≤ c) (y : Z) : Tendsto (mean · fun z => V (y * z) - V z) flat (𝓝 0) := by
  have t := (tendsto_flat (Z.pos y)).mul_const c
  rw [zero_mul] at t
  refine squeeze_zero_norm' ((eventually_flat 0).mono fun w h => ?_) t
  have e : mean w (fun z => V (y * z)) = ∫ z, w (Z.pos z - Z.pos y) * V z := by rw [← integral_mul_left_eq_self _ y]; simp [mean]
  have i : Integrable fun z => w (Z.pos z - Z.pos y) * V z := by
    simpa [shift, sub_eq_add_neg] using (h.isBdd.shift y).integrable_smul (μ := volume) v
  rw [h.mean_sub (V := fun z => V (y * z)) (by fun_prop) v, e, mean, ← integral_sub i (h.integrable_mul v), ← integral_mul_const, ← integral_comp_pos (Z := Z)]
  have j := integrable_comp_pos (Z := Z) ((h.integrable_abs_translate_sub (Z.pos y)).mul_const c)
  refine norm_integral_le_of_norm_le j (.of_forall fun z => ?_)
  rw [← sub_mul, ← Complex.ofReal_sub]
  exact norm_mul_le_of_le (Complex.norm_real _).le (b z)

theorem tendsto_mean_integral (a : IsBdd u) (k : Continuous (uncurry Φ)) (b : ∀ y z, ‖Φ y z‖ ≤ c)
    (t : ∀ y, Tendsto (mean · (Φ y)) flat (𝓝 0)) : Tendsto (mean · fun z => ∫ y, u y * Φ y z) flat (𝓝 0) := by
  have f := eventually_flat 0
  refine .congr' (f.mono fun w h => (h.mean_integral a k).2.symm) ?_
  simpa using tendsto_integral_filter_of_dominated_convergence (fun y => ‖u y‖ * (1 * c)) (f.mono fun w h => (h.mean_integral a k).1.1)
    (f.mono fun w h => .of_forall fun y => norm_mul_le_of_le (Complex.norm_real _).le (h.norm_mean_le (b y)))
    (a.integrable.norm.mul_const _) (.of_forall fun y => (t y).const_mul _)

theorem mean_adjoint (a : IsBdd u) (v : Continuous V) (k : Continuous W) (b : ∀ z, ‖V z‖ ≤ c) (d : ∀ z, ‖W z‖ ≤ r) {x}
    (t : Tendsto (mean · fun z => ∫ y, u y * (V z * W (y⁻¹ * z))) far (𝓝 x)) :
    Tendsto (mean · fun z => ∫ y, u y * (V (y * z) * W z)) far (𝓝 x) := by
  have n (z z') := norm_mul_le_of_le (b z) (d z')
  have := tendsto_mean_integral (Φ := fun y z => V (y * z) * W z - V z * W (y⁻¹ * z)) a (by fun_prop)
    (fun y z => norm_sub_le_of_le (n ..) (n ..)) fun y => by
      simpa using mean_translate (V := fun z => V z * W (y⁻¹ * z)) (by fun_prop) (fun _ => n ..) y
  refine (zero_add x ▸ (this.mono_left far_le).add t).congr' (((eventually_flat 0).filter_mono far_le).mono fun w h => ?_)
  have i := h.mean_integral (Φ := fun y z => V (y * z) * W z) a (by fun_prop)
  have j := h.mean_integral (Φ := fun y z => V z * W (y⁻¹ * z)) a (by fun_prop)
  beta_reduce
  rw [i.2, j.2, (h.mean_integral a (by fun_prop)).2, ← eq_sub_iff_add_eq, ← integral_sub i.1 j.1]
  congr 1; ext y
  rw [h.mean_sub (by fun_prop) (by fun_prop), mul_sub]

theorem mean_exp (s : ℝ) (h : ∀ t z, V (Z.real t * z) = V z) :
    Tendsto (mean · fun z => Complex.exp (s * Z.pos z * I) * V z) flat (𝓝 (if s = 0 then ∫ g, V g ∂haar Z else 0)) := by
  have f := eventually_flat 0
  have e (w) : mean w (fun z => Complex.exp (s * Z.pos z * I) * V z) = mean w (fun z => Complex.exp (s * Z.pos z * I)) * ∫ g, V g ∂haar Z := by
    simp only [mean, ← mul_assoc]
    rw [integral_pos_mul (fun ξ => w ξ * Complex.exp (s * ξ * I)) h, ← integral_comp_pos (Z := Z)]
  simp only [e]
  split_ifs with n
  · refine tendsto_const_nhds.congr' (f.mono fun w k => ?_)
    simp [n, mean, integral_complex_ofReal, integral_comp_pos, k.integral]
  have := mean_translate (V := fun z => Complex.exp (s * Z.pos z * I)) (c := 1) (by (have mathRule0 := @GaussianFoundations.Flow.continuous_pos; fun_prop)) (by simp [Complex.norm_exp]) (Z.real (.pi / s))
  have k (z : Z) : Complex.exp (s * Z.pos (Z.real (.pi / s) * z) * I) - Complex.exp (s * Z.pos z * I) = -2 * Complex.exp (s * Z.pos z * I) := by
    simp [mul_add, add_mul, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 n), Complex.exp_add]; ring
  simp only [k, mean_const_mul] at this
  simpa using (this.const_mul (-2)⁻¹).mul_const (∫ g, V g ∂haar Z)

theorem mean_null (k : Continuous u) (p : ∀ ε > 0, ∃ L : ℕ, ∀ z, L ≤ Z.pos z → -ε ≤ u z) {x} (t : Tendsto (mean · fun z => u z) far (𝓝 x))
    (n : x.re ≤ 0) (b : ∀ z, ‖V z‖ ≤ 1) : Tendsto (mean · fun z => u z * V z) far (𝓝 0) := by
  refine NormedAddGroup.tendsto_nhds_zero.2 fun ε q => ?_
  obtain ⟨L, p⟩ := p (ε / 4) (by positivity)
  filter_upwards [far_le (eventually_flat L), ((Complex.continuous_re.tendsto _).comp t).eventually_lt_const (n.trans_lt (half_pos q))] with w (h : IsFlat ..) l
  have i : Integrable fun z => w (Z.pos z) * u z := h.isBdd.integrable_smul k
  have j : Integrable fun z => w (Z.pos z) * (ε / 2) := h.isBdd.integrable.mul_const _
  refine (norm_integral_le_of_norm_le (i.add j) (.of_forall fun z => ?_)).trans_lt ?_
  · rcases lt_or_ge (Z.pos z) L with l | l
    · simp [h.far l]
    rw [Pi.add_apply, ← mul_add]
    refine norm_mul_le_of_le (Complex.norm_of_nonneg (h.3 _)).le ?_
    grw [norm_mul, b, mul_one, Complex.norm_real]
    exact abs_le.2 ⟨by linarith [p z l], by linarith⟩
  simp only [comp, mean, ← Complex.ofReal_mul, integral_complex_ofReal, Complex.ofReal_re] at l
  rw [integral_add' i j, integral_mul_const, integral_comp_pos, h.integral]; linarith

end GaussianFoundations.Zeros.Formula
end
end

