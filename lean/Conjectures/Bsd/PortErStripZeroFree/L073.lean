import Conjectures.Bsd.PortErStripZeroFree.L059
import Conjectures.Bsd.PortErStripZeroFree.L069

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- CurveSquare/Regular.lean
section
noncomputable section
namespace GaussianFoundations.Rules
open Filter Topology GaussianFoundations.Flow
variable {L : Lin} [World L] {Z : Flow} {C : Square L Z} {A B K T X X' Y Y' : L.Sub Unit} {α : Z → ℝ} {w ε : ℝ}

theorem mem_of_near {P : Class L} (c : P.IsCopyClosedClass) (h : ∀ δ > 0, ∃ Q X, Indep B Q ∧ 0 < rk Q ∧ P X ∧ dist (B ⊓ Q) X ≤ δ * rk Q) : P B := by
  refine (c.closed _).closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨δ, hδ, small⟩ := exists_pos_mul_lt (half_pos hε) (2 / ε + 1)
  obtain ⟨Q, X, i, q, m, near⟩ := h δ hδ
  obtain ⟨S, T, cS, cT, d, oB, oQ⟩ := i.exists_countable
  have k (n : ℕ) : ∃ R Y, P Y ∧ On Sᶜ R ∧ (1 - rk R) * (1 + n * rk Q) ≤ 1 ∧ dist (B ⊓ R) Y ≤ n * (δ * rk Q) := by
    induction n with
    | zero => exact ⟨⊥, ⊥, by simp⟩
    | succ n ih =>
      obtain ⟨R, Y, m', o, r, near'⟩ := ih
      obtain ⟨A, cA, oA⟩ := exists_on R
      obtain ⟨g, fix, d'⟩ := exists_copy cS cT cA d
      have o' : On Sᶜ (perm g Q) := On.compl (On.image oQ g) (Site.image_of_fix fix ▸ (Set.disjoint_image_iff g.injective).2 d)
      rw [← (perm g).dist_eq, Hom.map_inf, On.fixed oB fix] at near
      refine ⟨R ⊔ perm g Q, Y ⊔ perm g X, P.sup m' (c.perm g m), by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))), ?_, ?_⟩ <;> push_cast
      · rw [(On.indep oA (On.image oQ g) d').rk_sup, Emb.rk_eq]
        have := sub_nonneg.2 (rk_le_one R)
        linarith [show 0 ≤ (1 - rk R) * ((n + 1) * rk Q ^ 2) by positivity]
      · rw [(On.indep_compl oB o).inf_sup (On.indep_compl oB o')]; exact (dist_sup_sup ..).trans (by linarith)
  obtain ⟨R, Y, m, o, r, near⟩ := k ⌈2 / ε / rk Q⌉₊
  have l₁ := (div_le_iff₀ q).1 (Nat.le_ceil (2 / ε / rk Q))
  have l₂ := (lt_div_iff₀ q).1 (sub_lt_iff_lt_add.2 (Nat.ceil_lt_add_one (a := 2 / ε / rk Q) (by positivity)))
  have r' := sub_nonneg.2 (rk_le_one R)
  have : (1 - rk R) * (2 / ε) ≤ 1 := by nlinarith
  rw [← mul_div_assoc, div_le_one hε] at this
  refine ⟨Y, m, (dist_triangle_left _ _ (B ⊓ R)).trans_lt ?_⟩
  rw [dist_of_le inf_le_left, (On.indep_compl oB o).rk_inf]; nlinarith [rk_le_one B, rk_le_one Q]

theorem mul_excess_le_gap_quotient (h' : IsSubbundlePair Y' X) (k' : IsSubbundlePair Y' X') (h : X ≤ Y) (k : X' ≤ Y) (v w : ℝ) : (w - v) * exc X X' ≤
    (h0 Y' Y v - (ht Y' - ht X + v * (rk X - rk Y'))) + (h0 Y' Y w - (ht Y' - ht X' + w * (rk X' - rk Y'))) := by
  unfold exc
  linarith [le_h0' (Bdl.inf h'.2 k'.2) (le_inf h'.3 k'.3) (inf_le_of_left_le h) v, le_h0' (Bdl.sup h'.2 k'.2) (le_sup_of_le_left h'.3) (sup_le h k) w,
    ht_sup_add_inf h'.2 k'.2, congrArg (v * ·) (rk_sup_add_inf X X')]

theorem layer {S} (s : IsSubbundlePair K T) (h : IsSubbundlePair Y' Y) (k : On S K := by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) (t : On S T := by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) (y' : On Sᶜ Y' := by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) (y : On Sᶜ Y := by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) :
    IsSubbundlePair (K ⊔ Y' ⊓ T) (K ⊔ Y ⊓ T) ∧ rk (K ⊔ Y ⊓ T) - rk (K ⊔ Y' ⊓ T) = (rk T - rk K) * (rk Y - rk Y') ∧
    ht (K ⊔ Y' ⊓ T) - ht (K ⊔ Y ⊓ T) = (rk T - rk K) * (ht Y' - ht Y) + (rk Y - rk Y') * (ht K - ht T) ∧
    ∀ v w, h0 (K ⊔ Y' ⊓ T) (K ⊔ Y ⊓ T) (v - w) ≤ (rk T - rk K) * h0 Y' Y v + h0 K T (-w) := by
  have p : Adds Y' Y K T (K ⊔ Y' ⊓ T) (K ⊔ Y ⊓ T) := by simpa using adds_layer h s (On.indep_compl (S := S) (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))))).symm
  have r {Y} (y : On Sᶜ Y) : rk (K ⊔ Y ⊓ T) = rk K + rk Y * (rk T - rk K) := by
    simpa using rk_layer_pow (On.indep_compl t y).symm (On.indep_compl k y).symm s.3
  refine ⟨p.isSubbundlePair_tensor, by rw [r y, r y']; ring, p.ht_eq, fun v w => (p.symm.h0_le_add w _).trans ?_⟩
  rw [add_sub_cancel]; nlinarith [h0_nonneg s (-w), rk_le_one Y, rk_nonneg Y']

variable [C.Wide]

private theorem image (F : Factor C) (f : C.Fin α) (l : w ≤ F.width) (A) (o : F.Off A := by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) :
    rk (F.K α ⊓ F.T w ⊔ F.Γ A ⊓ F.T w) - rk (F.K α ⊓ F.T w) = (h0 ⊥ A w - h0 ⊥ A (w - mass α)) / F.width ∧
    comass α / F.width * h0 ⊥ A (w - mass α) ≤ ht (F.K α ⊓ F.T w) - ht (F.K α ⊓ F.T w ⊔ F.Γ A ⊓ F.T w) := by
  have s := F.subq_K_inf_T (F.bundle_kernel_of_finite f) w
  have n : Neutral (F.Γ A ⊓ F.T w) := by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))
  have low := F.comass_mul_le f.1 (Bdl.inf s.1 n.1) (by order)
  have r := F.rk_Γ_K A f.profile l; have r' := F.rk_Γ_T A l
  rw [inf_inf_distrib_right, inf_comm] at r
  rw [mul_comm, ← eq_div_iff F.width_pos.ne'] at r r'
  rw [r] at low
  exact ⟨by linear_combination rk_sup_add_inf (F.K α ⊓ F.T w) (F.Γ A ⊓ F.T w) + r' - r, by linear_combination low + ht_sup_add_inf s.1 n.1 + n.2⟩

set_option maxHeartbeats 2400000 in
private theorem near_max (y' : C.Alg Y') (y : C.Alg Y) (h : IsSubbundlePair Y' Y) (a : ℝ) (hε : 0 < ε) : ∃ (F : Factor C) (w : ℝ), 0 < w ∧ w ≤ F.width ∧
    On F.sitesᶜ Y' ∧ On F.sitesᶜ Y ∧ ∀ᶠ α in C.thin, ∃ X, C.Alg X ∧ IsSubbundlePair (F.K α ⊓ F.T w ⊔ Y' ⊓ F.T w) X ∧ X ≤ F.K α ⊓ F.T w ⊔ Y ⊓ F.T w ∧
      mass α / F.width * (h0 Y' Y (-a) - 11 * ε) ≤
        ht (F.K α ⊓ F.T w ⊔ Y' ⊓ F.T w) - ht X + (-a - w) * (rk X - rk (F.K α ⊓ F.T w ⊔ Y' ⊓ F.T w)) := by
  have b' := isSubbundlePair_bot h.1
  obtain ⟨m, mε, ma, tail⟩ := ((eventually_ge_atTop ε).and ((eventually_ge_atTop |a|).and ((tendsto_h1 b').eventually_le_const hε))).exists
  obtain ⟨v, (va : v < -a), top⟩ := ((eventually_lt_atBot (-a)).and ((tendsto_h0 (isSubbundlePair_top h.2)).eventually_le_const hε)).exists
  obtain ⟨S, c, o', o⟩ := Site.exists_large ((eventually_on Y').and (eventually_on Y))
  obtain ⟨F, l, d⟩ := C.exists_factor c (3 * m)
  replace o := On.compl o d.symm; replace o' := On.compl o' d.symm
  have k := F.width_pos; have m0 := hε.trans_le mε
  rw [abs_le] at ma
  have values {Y} (y : C.Alg Y) (o : On F.sitesᶜ Y) {b : ℝ} (p : 0 < b) : ∀ᶠ α in C.thin, ∀ B ≤ Y,
      b * exc (F.K α ⊓ F.T (3 * m) ⊔ F.Γ B ⊓ F.T (3 * m)) (F.K α ⊓ F.T (3 * m) ⊔ Y ⊓ F.T (3 * m)) ≤ ε * (mass α / F.width) := by
    obtain ⟨δ, q, e⟩ := F.values y o (ε / F.width / b) (by positivity)
    filter_upwards [C.eventually_diagonal q] with α d B le
    grw [← sup_inf_assoc_of_le Y inf_le_right, excess_inf_le₂, F.excess_jets_le₃ (F.Γ B), (excess_eq_zero₂ (b := F.T _)).2 (by simp)]
    rw [add_zero]
    refine le_trans (mul_le_mul_of_nonneg_left (excess_mono₃ (F.Γ_mono le) le_rfl) p.le) ?_
    grw [e α d.1]
    apply le_of_eq; field_simp
  refine ⟨F, 3 * m, by positivity, l, o', o, ?_⟩
  filter_upwards [F.jets (by positivity) l hε, C.eventually_diagonal one_pos, C.eventually_mass_le hε, values y o (sub_pos.2 va),
    values y' o' (b := a + 3 * m) (by linarith [ma.1])] with α ⟨mw, _, jets⟩ d small e e'
  have s := F.subq_K_inf_T (F.bundle_kernel_of_finite d.fin) (3 * m)
  have r := F.rk_jets d.1.1 mw l
  have r0 := div_pos d.mass_pos k
  have hB := h0_step h a; have sB := subquotient_left_step h a
  obtain ⟨rB, dB⟩ := image F d.fin l (step Y' Y a) ⟨C.reg_step (C.alg_reg y') (C.alg_reg y) h a, on_step h o' o a⟩
  replace e := e _ (step_le h a); replace e' := e' _ le_rfl
  generalize step Y' Y a = B at *
  replace rB := rB.trans_le (c := mass α / F.width * rk B) (by rw [div_mul_eq_mul_div]; gcongr; linarith [h0_le_add' B (sub_le_self (3 * m) d.mass_pos.le)])
  rw [d.comass] at dB
  replace dB := (mul_le_mul_of_nonneg_left (le_h0_bot sB.2 le_rfl _) r0.le).trans dB
  obtain ⟨ρ, rY, lack⟩ : ∃ ρ, mass α / F.width * ρ ≤ (h0 ⊥ Y' (3 * m) - h0 ⊥ Y' (3 * m - mass α)) / F.width ∧ (a + 3 * m) * (rk Y' - ρ) ≤ 4 * ε := by
    refine ⟨rk (step ⊥ Y' (-(3 * m - mass α))), ?_, ?_⟩
    · rw [div_mul_eq_mul_div]; gcongr ?_ / _; have := h0_add_le b' (3 * m - mass α) (3 * m); rw [rk_bot] at this; linarith
    · nlinarith [mul_quot_step_le b' (-(3 * m - mass α)) m, rk_mono (step_le b' (-(3 * m - mass α))), ma.2]
  rw [← (image F d.fin l Y').1] at rY
  have u₁ := (layer (S := F.sites) s (isSubbundlePair_top h.2)).2.2.2 v (3 * m)
  have u₂ := (layer (S := F.sites) s b').2.2.2 (3 * m) (3 * m)
  have P := (layer (S := F.sites) s h).1
  have sub : F.K α ⊓ F.T (3 * m) ⊔ F.Γ Y' ⊓ F.T (3 * m) ≤ F.K α ⊓ F.T (3 * m) ⊔ F.Γ B ⊓ F.T (3 * m) := by grw [F.Γ_mono sB.3]
  have aK : C.Alg (F.K α ⊓ F.T (3 * m)) := by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))
  have bK := s.1
  generalize F.K α ⊓ F.T (3 * m) = K at *
  rw [r] at u₁ u₂; rw [top_inf_eq, sup_eq_right.2 s.3] at u₁; rw [bot_inf_eq, sup_bot_eq] at u₂
  have bX : Bdl (K ⊔ F.Γ B ⊓ F.T (3 * m)) := by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))
  refine ⟨(K ⊔ F.Γ B ⊓ F.T (3 * m)) ⊓ (K ⊔ Y ⊓ F.T (3 * m)) ⊔ (K ⊔ Y' ⊓ F.T (3 * m)), by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_)),
    ⟨P.1, Bdl.sup (Bdl.inf bX P.2) P.1, le_sup_right⟩, sup_le inf_le_right P.3, ?_⟩
  replace u₁ := (le_h0' (Bdl.sup bX P.2) le_sup_right (by simp [s.3]) _).trans u₁
  replace u₂ := (le_h0' (Bdl.inf bX P.1) (by simp) inf_le_right _).trans u₂
  generalize K ⊔ F.Γ B ⊓ F.T (3 * m) = X, K ⊔ F.Γ Y' ⊓ F.T (3 * m) = X', K ⊔ Y ⊓ F.T (3 * m) = Q, K ⊔ Y' ⊓ F.T (3 * m) = Q' at *
  have m₁ := ht_sup_add_inf (Bdl.inf bX P.2) P.1; have m₂ := rk_sup_add_inf (X ⊓ Q) Q'
  rw [inf_assoc, inf_eq_right.2 P.3] at m₁ m₂
  rw [exc] at e; rw [excess_eq_rank_sub_rank_inf₂] at e'
  have t : 0 ≤ a + 3 * m := by linarith [ma.1]
  have hY : h0 ⊥ Y' (3 * m) ≤ 3 * m * rk Y' - ht Y' + ε := by
    have := h0_sub_h1 ⊥ Y' (3 * m); rw [ht_bot, rk_bot] at this; linarith [h1_anti b' (by linarith : m ≤ 3 * m)]
  rw [hB]; generalize mass α / F.width = q at *
  linear_combination m₁ + ht_sup_add_inf bX P.2 + (a + 3 * m) * (m₂ + rk_sup_add_inf X Q) + u₁ + u₂ + 2 * jets + e + e' + dB +
    mul_le_mul_of_nonneg_left (add_le_add (add_le_add rB rY) (rk_mono (inf_le_inf_right Q' sub))) t +
    q * (top + hY + lack + small + mul_le_mul_of_nonneg_left (rk_le_one B) d.mass_pos.le)

namespace Square

theorem alg_step (y' : C.Alg Y') (y : C.Alg Y) (h : IsSubbundlePair Y' Y) (a : ℝ) : C.Alg (step Y' Y a) := by
  refine mem_of_near C.copious_alg fun δ hδ => ?_
  obtain ⟨b, close, (lt : b < a)⟩ := (((Metric.tendsto_nhds.1 (tendsto_step h a) _ (half_pos hδ)).filter_mono
    (nhdsWithin_mono a Set.Iio_subset_Iic_self)).and self_mem_nhdsWithin).exists
  obtain ⟨c, hc, rfl⟩ : ∃ c > 0, b = a - 2 * c := ⟨(a - b) / 2, by linarith, by ring⟩
  obtain ⟨ε, hε, small⟩ := exists_pos_mul_lt (mul_pos hc (half_pos hδ)) 28
  obtain ⟨F, w, p, l, o', o, near⟩ := near_max y' y h (a - c) hε
  obtain ⟨α, ⟨X, x, sX, lX, near⟩, ⟨mw, low, jets⟩, d⟩ := (near.and ((F.jets p l hε).and (C.eventually_diagonal one_pos))).exists
  have s := F.subq_K_inf_T (F.bundle_kernel_of_finite d.fin) w
  have r := F.rk_jets d.1.1 mw l
  have r0 := div_pos d.mass_pos F.width_pos
  have rQ : rk (F.T (mass α)) = mass α / F.width := by rw [eq_div_iff F.width_pos.ne', mul_comm, F.rk_T (mw.trans l), max_eq_left d.mass_pos.le]
  have os := on_step h o' o
  have oa := os a
  have cut : (F.K α ⊓ F.T w ⊔ step Y' Y a ⊓ F.T w) ⊓ F.T (mass α) = step Y' Y a ⊓ F.T (mass α) := by
    have := inf_sup_indep (X := F.K α) (Y := F.T (mass α)) (Q := step Y' Y a) F.indep F.indep
    rw [F.K_inf_T_eq_bot d.1.1 (mw.trans l) le_rfl, bot_sup_eq] at this
    have t := F.T_mono mw
    exact le_antisymm (le_inf (le_trans (by order) this.ge) inf_le_right) (by order)
  refine ⟨F.T (mass α), X ⊓ F.T (mass α), F.indep', rQ ▸ r0, by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_)), ?_⟩
  grw [← cut, dist_inf_inf, dist_self, add_zero, rQ]
  replace low := slopesGe_zero.1 low _ s.1 le_rfl s.3
  have oK : On F.sites (F.K α ⊓ F.T w) := by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))
  generalize F.K α ⊓ F.T w = K at *
  have up := fun v => (layer (S := F.sites) s h).2.2.2 v w
  have lay t := layer s (subquotient_left_step h t) oK (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) o' (os t)
  have gap t : h0 (K ⊔ Y' ⊓ F.T w) (K ⊔ Y ⊓ F.T w) (-t - w) - (ht (K ⊔ Y' ⊓ F.T w) - ht (K ⊔ step Y' Y t ⊓ F.T w) +
      (-t - w) * (rk (K ⊔ step Y' Y t ⊓ F.T w) - rk (K ⊔ Y' ⊓ F.T w))) ≤ 2 * ε * (mass α / F.width) := by
    have := up (-t)
    rw [(lay t).2.1, (lay t).2.2.1, r]; rw [h0_step h, r] at this; rw [r] at low
    linarith [mul_le_mul_of_nonneg_left low (sub_nonneg.2 (rk_mono (le_step h t))),
      mul_le_mul_of_nonneg_left ((sub_le_self _ (rk_nonneg Y')).trans (rk_le_one (step Y' Y t))) (mul_pos hε r0).le]
  have e₁ := mul_excess_le_gap_quotient (lay a).1 sX (by grw [step_le h]) lX (-a - w) (-(a - c) - w)
  have e₂ := mul_excess_le_gap_quotient sX (lay (a - 2 * c)).1 lX (by grw [step_le h]) (-(a - c) - w) (-(a - 2 * c) - w)
  have two := layer s (subquotient_step_step_of_le h lt.le) oK (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) (os _) (os _)
  have tri := excess_triangle₄ X (K ⊔ step Y' Y (a - 2 * c) ⊓ F.T w) (K ⊔ step Y' Y a ⊓ F.T w)
  rw [excess_of_ge₂ two.1.3, two.2.1, r] at tri; rw [dist_comm, dist_of_le (step_anti h lt.le)] at close; rw [r] at up
  rw [dist_eq_excess_add_excess]; refine le_of_mul_le_mul_left ?_ hc
  generalize mass α / F.width = q at *
  linear_combination e₁ + e₂ + gap a + gap (a - 2 * c) + 2 * (near + up (-(a - c)) + jets) + c * tri + c * q * close.le + q * small.le

theorem reg_alg : C.Reg ≤ C.Alg := C.reg_le fun _ _ => alg_step

theorem alg_smoothing (a : C.Alg A) (b w : ℝ) : C.Alg (smoothing b A w) := reg_alg (C.reg_smoothing (C.alg_reg a) b w)
theorem alg_peak (a : C.Alg A) (w : ℝ) : C.Alg (peak A w) := reg_alg (C.reg_peak (C.alg_reg a) w)

theorem tr_smoothing (a : C.Alg A) (u : Z) (b w : ℝ) : C.tr u (smoothing b A w) = smoothing (Z.exp u * b) (C.tr u A) (Z.exp u * w) := by
  have k {A : L.Sub Unit} (a : C.Alg A) u b w : let X := C.tr u (smoothing b A w)
      Bdl X ∧ Z.exp u * hp b A w = -ht X - |Z.exp u * b| * exc X (C.tr u A) + Z.exp u * w * rk X := by
    have s := alg_smoothing a b w
    have h := ht_tr s (subbundle_smoothing ..) u
    exact ⟨h.1, by rw [h.2, (C.tr u).exc_apply_apply s a, (C.tr u).rk_eq s, hp_eq, abs_mul, abs_of_pos (Z.exp_pos u)]; ring⟩
  have e := Z.exp_pos u
  have k₁ := k a u b w; have k₂ := k (C.alg_tr u a) u⁻¹ (Z.exp u * b) (Z.exp u * w)
  simp only [C.tr_tr _ _ a, mul_inv_cancel, C.tr_one a, exp_inv, inv_mul_cancel_left₀ e.ne'] at k₂
  have s := alg_smoothing (C.alg_tr u a) (Z.exp u * b) (Z.exp u * w)
  refine (le_smoothing k₁.1 (((inv_mul_le_iff₀ e).1 (k₂.2.trans_le (le_hp k₂.1 ..))).trans k₁.2.le)).antisymm ?_
  simpa [C.tr_tr _ _ s, C.tr_one s] using (C.tr u).mono (C.alg_tr _ s) (alg_smoothing a b w)
    (le_smoothing k₂.1 (((le_inv_mul_iff₀ e).2 (k₁.2.trans_le (le_hp k₁.1 ..))).trans k₂.2.le))

end Square
end GaussianFoundations.Rules
end
end

-- CurveSquare/WidthIndependence/Points.lean
section
noncomputable section
namespace GaussianFoundations.Rules.Flatness
open Filter Topology GaussianFoundations.Flow Set
variable {L : Lin} [World L] {Z : Flow} {C : Square L Z} {F G : Factor C} {A B P X Y : L.Sub Unit} {N : ℕ → L.Sub Unit} {α ψ : Z → ℝ}
  {a d m w η : ℝ}

structure Tangent (e : ℝ → ℝ) (a d : ℝ) : Prop where
  le {b} : 0 ≤ b → e b ≤ e a + d * (b - a)
  near {η : ℝ} : 0 < η → ∃ τ > 0, τ ≤ a ∧ ∀ t > 0, t ≤ τ → e a - e (a - t) ≤ t * (d + η)

theorem exists_tangent {e : ℝ → ℝ} (c : ConcaveOn ℝ (Ici 0) e) (p : 0 < a) : ∃ d, Tangent e a d := by
  have m {x y} (hx : x ∈ Ico 0 a) (l : x ≤ y) (n : y ≠ a) : slope e a y ≤ slope e a x := c.slope_anti p.le ⟨hx.1, hx.2.ne⟩ ⟨hx.1.trans l, n⟩ l
  have n := (nonempty_Ico.2 p).image (slope e a)
  have lb {b} (l : a < b) : slope e a b ∈ lowerBounds (slope e a '' Ico 0 a) := forall_mem_image.2 fun x h => m h (h.2.trans l).le l.ne'
  refine ⟨sInf (slope e a '' Ico 0 a), fun {b} hb => ?_, fun hη => ?_⟩
  · obtain l | rfl | l := lt_trichotomy b a
    · have := csInf_le ⟨_, lb (lt_add_one a)⟩ (mem_image_of_mem _ ⟨hb, l⟩)
      rw [slope_def_field, le_div_iff_of_neg (sub_neg.2 l)] at this; linarith
    · simp
    · have := le_csInf n (lb l)
      rw [slope_def_field, div_le_iff₀ (sub_pos.2 l)] at this; linarith
  · obtain ⟨_, ⟨b, hb, rfl⟩, l⟩ := Real.lt_sInf_add_pos n hη
    refine ⟨a - b, sub_pos.2 hb.2, sub_le_self _ hb.1, fun t ht k => ?_⟩
    have := (m hb (y := a - t) (by linarith) (by linarith)).trans l.le
    rw [slope_def_field, div_le_iff_of_neg (by linarith)] at this; linarith

variable (C) in
def energy (ψ : Z → ℝ) (a : ℝ) : ℝ := limUnder atTop (C.defect ψ a)

section
variable [C.Wide] (f : C.Fin ψ)
include f

theorem energy_eq (p : 0 ≤ a) (l : mass ψ + a ≤ F.width) : energy C ψ a = F.width * ht (F.K ψ ⊓ F.T (mass ψ + a)) - a * comass ψ :=
  (F.tendsto_defect f.1 p l (F.bundle_kernel_inf_truncation f l).1).limUnder_eq

theorem tendsto_energy (p : 0 ≤ a) : Tendsto (C.defect ψ a) atTop (𝓝 (energy C ψ a)) :=
  let ⟨F, l⟩ := C.exists_wide (mass ψ + a)
  tendsto_nhds_limUnder ⟨_, F.tendsto_defect f.1 p l (F.bundle_kernel_inf_truncation f l).1⟩

theorem concave_energy : ConcaveOn ℝ (Ici 0) (energy C ψ) := by
  refine ⟨convex_Ici 0, fun a ha b hb s t hs ht e => le_of_tendsto_of_tendsto'
    (((tendsto_energy f ha).const_mul s).add ((tendsto_energy f hb).const_mul t)) (tendsto_energy f (convex_Ici 0 ha hb hs ht e)) fun v => ?_⟩
  obtain ⟨G, l⟩ := C.exists_wide (comass ψ + v)
  simp only [Square.defect, smul_eq_mul, ← C.V_adj f.1, ← G.h0_K_T f.1.adj l]
  generalize G.K _ ⊓ G.T _ = K
  have h := le_h0_bot (subbundle_peak K (mass ψ + (s * a + t * b))) (peak_le ..)
  obtain rfl := eq_sub_of_add_eq e
  have := G.width_pos
  linear_combination G.width * (h0_eq_peak K (mass ψ + ((1 - t) * a + t * b)) + (1 - t) * h (mass ψ + a) + t * h (mass ψ + b))

theorem exists_step (F : Factor C) (p : 0 < a) (T : Tangent (energy C ψ) a d) (hη : 0 < η) : ∃ (G : Factor C) (P : L.Sub Unit), ∃ t > 0,
    Disjoint F.sites G.sites ∧ C.Alg P ∧ On G.sites P ∧ P ≤ G.K (Z.adj ψ) ∧
      (∀ m ≤ t, m * rk P ≤ h0 ⊥ P (mass ψ + a) - h0 ⊥ P (mass ψ + a - m)) ∧ G.width * (1 - rk P) ≤ comass ψ + d + η ∧
        energy C ψ a - a * η < C.defect ψ a (G.width / 2 - comass ψ) := by
  obtain ⟨τ, hτ, l, h⟩ := T.near (η := η / 4) (by positivity)
  obtain ⟨v, hv⟩ := eventually_atTop.1 <| (((tendsto_energy f (a := a - τ / 2) (by linarith)).sub (tendsto_energy f (sub_nonneg.2 l))).eventually_lt_const
    (u := τ / 2 * (d + η)) (by linarith [h τ hτ le_rfl, T.le (b := a - τ / 2) (by linarith), mul_pos hτ hη])).and
      ((tendsto_energy f p.le).eventually_const_lt (sub_lt_self _ (mul_pos p hη)))
  obtain ⟨G, k, o⟩ := C.exists_factor F.countable (2 * (v + comass ψ))
  have := G.width_pos
  set P := peak (G.K (Z.adj ψ)) (mass ψ + (a - τ / 2))
  have b : Bdl P := subbundle_peak ..
  have e : _ = -ht P + _ * rk P := h0_eq_peak ..
  refine ⟨G, P, τ / 2, by positivity, o, C.alg_peak (G.alg_K _) _, on_peak (G.on_K _) _, peak_le .., fun m hm => ?_, ?_, (hv _ (by linarith)).2⟩
  · linarith [le_h0_bot b le_rfl (mass ψ + a), h0_le_add' P (v := mass ψ + (a - τ / 2)) (w := mass ψ + a - m) (by linarith),
      (h0_peak (G.K (Z.adj ψ)) le_rfl : h0 ⊥ P _ = _)]
  · have h := (hv (G.width - comass ψ) (by linarith)).1.le
    simp only [Square.defect, add_sub_cancel, ← C.V_adj f.1, ← G.h0_K f.1.adj] at h
    refine le_of_mul_le_mul_left ?_ (half_pos hτ)
    linear_combination h + G.width * (e + le_h0_bot b (peak_le ..) (mass ψ + (a - τ)))

end

def Cut (F : Factor C) (X : L.Sub Unit) (w : ℝ) : Prop := ∃ J, ∃ v ≤ F.width, X = F.van J ⊓ F.T v ∧ w = v - C.degree J

namespace Cut
variable (h : Cut F X w)
include h

theorem const : C.Const X := by obtain ⟨J, v, -, rfl, -⟩ := h; (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))
theorem on_sites : On F.sites X := by obtain ⟨J, v, -, rfl, -⟩ := h; (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))
theorem rk_eq : F.width * rk X = max w 0 := by obtain ⟨J, v, l, rfl, rfl⟩ := h; exact F.rk_van_T J l
theorem eq_bot (l : w ≤ 0) : X = ⊥ := (F.eq_of_le bot_le (by simp [h.rk_eq, l])).symm

theorem rk_Γ (o : F.Off A) : F.width * rk (F.Γ A ⊓ X) = h0 ⊥ A w := by
  obtain ⟨J, v, l, rfl, rfl⟩ := h; rw [← inf_assoc, F.rk_sections o.1 o.2 l]

theorem kernel [C.Wide] (f : C.Fin ψ) (a : ℝ) (p : 0 ≤ a) (e : w = mass ψ + a := by ring) :
    F.width * rk (F.K ψ ⊓ X) = a ∧ F.width * ht (F.K ψ ⊓ X) = a * comass ψ + energy C ψ a ∧
      ∀ v, F.width * h1 ⊥ (F.K ψ ⊓ X) v = energy C ψ a - C.defect ψ a (v - comass ψ) := by
  obtain ⟨J, v, l, rfl, rfl⟩ := h
  have l' := (sub_le_self v (C.degree_nonneg J)).trans l
  have r := F.rk_van_K J f.profile l
  have k := energy_eq f p (e ▸ l')
  rw [e, add_sub_cancel_left, max_eq_left p] at r
  rw [← e, ← (F.ht_van_K J f.1 l (F.bundle_kernel_inf_truncation f l').1).2] at k
  rw [inf_left_comm, ← inf_assoc]
  refine ⟨r, by linarith, fun x => ?_⟩
  rw [Square.defect, add_sub_cancel, ← e, ← F.h0_van_K J f.1 l]
  have := h0_sub_h1 ⊥ (F.van J ⊓ F.K ψ ⊓ F.T v) x
  rw [ht_bot, rk_bot] at this
  linear_combination -F.width * this - k - x * r

end Cut

def General (F : Factor C) (N : ℕ → L.Sub Unit) (m : ℝ) (X : L.Sub Unit) (w : ℝ) : Prop := ∀ s : Finset ℕ, Cut F (X ⊓ s.inf N) (w - s.card * m)

theorem General.cut (h : General F N m X w) : Cut F X w := by simpa using h ∅
theorem General.one (h : General F N m X w) (k : ℕ) : Cut F (X ⊓ N k) (w - m) := by simpa using h {k}
theorem General.point (h : General F N m ⊤ w) (k : ℕ) : Cut F (N k) (w - m) := by simpa using h {k}

def point (F : Factor C) (α : Z → ℝ) (y : C.Point) (k : ℕ) : L.Sub Unit := F.van (C.graph y (Z.shift (Z.real (3 * k)) α))

theorem Cut.general (h : Cut F X w) (t : Thin 1 1 α) : ∀ᶠ y in C.generic, General F (point F α y) (mass α) X w := by
  obtain ⟨J, v, l, rfl, rfl⟩ := h
  filter_upwards [F.val_K, F.van_add_graph J] with y k j s
  let β (k : ℕ) := Z.shift (Z.real (3 * k)) α
  have p k : IsProfile (β k) := t.1.shift _
  have q (s : Finset ℕ) : IsProfile (∑ k ∈ s, β k) := .sum fun k _ => p k
  suffices h : s.inf (point F α y) = F.van (C.graph y (∑ k ∈ s, β k)) ∧ mass (∑ k ∈ s, β k) = s.card * mass α from
    ⟨_, v, l, by rw [h.1, inf_right_comm, ← j _ (q s)], by rw [map_add, C.degree_graph y (q s), h.2, sub_sub]⟩
  induction s using Finset.cons_induction with
  | empty => simp [← (k 0 .zero).2]
  | cons i s n ih =>
    rw [Finset.sum_cons, mass_add (p i) (q s), ih.2, Finset.inf_cons, ih.1, Finset.card_cons]
    refine ⟨?_, by simp [β]; ring⟩
    have e : β i + ∑ k ∈ s, β k = β i ⊔ ∑ k ∈ s, β k := funext fun σ => by
      by_cases z : β i σ = 0
      · simpa [z] using (q s).1 σ
      have : ∑ k ∈ s, β k σ = 0 := Finset.sum_eq_zero fun k hk => by_contra fun z' => by
        have := (dist_triangle_left ..).trans (add_le_add ((t.shift _).near z) ((t.shift _).near z'))
        rw [one_mul, one_mul, Z.dist_real, ← mul_sub, abs_mul, ← Real.dist_eq, Nat.dist_cast_real, abs_of_pos three_pos] at this
        linarith [Nat.pairwise_one_le_dist (show i ≠ k by rintro rfl; exact n hk)]
      simpa [this] using (p i).1 σ
    rw [e, ← (k _ ((p i).sup (q s))).2, F.K_sup (p i) (q s), (C.val y).map_inf (k _ (p i)).1 (k _ (q s)).1, (k _ (p i)).2, (k _ (q s)).2]; rfl

theorem eventually_value (a : C.Alg P) (o : On G.sites P) (p : IsProfile α) : ∀ᶠ y in C.generic, ∀ k, ∃ Q : L.Sub Unit,
    On G.sites Q ∧ rk Q = rk P ∧ exc (F.Γ P) (point F α y k ⊔ Q) = exc (F.Γ P) (F.K α ⊔ P) := by
  refine eventually_countable_forall.2 fun k => ?_
  have a' := C.alg_tr (Z.real (3 * k)) a
  have c := F.const_Γ P
  filter_upwards [F.val_K, C.eventually_dom a', C.eventually_dom (C.const_alg c), C.val_const c, C.on_val a' (C.on_tr a o _)] with y v d d' e o
  obtain ⟨v, v'⟩ := v _ (p.shift (Z.real (3 * k)))
  refine ⟨_, o, by rw [(C.val y).rk_eq d, (C.tr _).rk_eq a], ?_⟩
  rw [← (C.tr (Z.real (3 * k))).exc_apply_apply (C.const_alg c) (Class.sup _ (F.alg_K α) a), C.tr_const _ c, (C.tr _).map_sup (F.alg_K α) a, F.tr_K p,
    ← (C.val y).exc_apply_apply d' (Class.sup _ v d), e, (C.val y).map_sup v d, v', point]

theorem h1_add_le (x : IsSubbundlePair X B) (y : IsSubbundlePair Y B) (e : X ⊔ Y = B) (w : ℝ) : h1 X B w + h1 Y B w ≤ h1 (X ⊓ Y) B w := by
  refine le_sub_iff_add_le.1 (h1_le x fun X' b l k => le_sub_comm.1 (h1_le y fun Y' b' l' k' => ?_))
  have h := le_h1 ⟨Bdl.inf x.1 y.1, x.2, by order⟩ (Bdl.inf b b') (inf_le_inf l l') (by order) w
  have s := ht_sup_add_inf b b'
  have r := rk_sup_add_inf X' Y'
  rw [show X' ⊔ Y' = B by order] at s r
  linear_combination h + s - w * r

theorem sum_h1_le {n : ℕ} (b : Bdl B) (c : ∀ k, Bdl (N k)) (r : ∀ s : Finset ℕ, s.card ≤ n → F.width * rk (B ⊓ s.inf N) = a - s.card * m) (w : ℝ)
    (s : Finset ℕ) (l : s.card ≤ n) : ∑ k ∈ s, h1 (B ⊓ N k) B w ≤ h1 (B ⊓ s.inf N) B w := by
  induction s using Finset.cons_induction with
  | empty => simp [b]
  | cons k s _ ih =>
    have e := r _ l
    rw [Finset.card_cons] at l e
    have e' := r {k} (by simp; omega)
    rw [Finset.inf_cons, inf_inf_distrib_left] at e ⊢
    rw [Finset.sum_cons]
    refine (add_le_add le_rfl (ih (by omega))).trans (h1_add_le ⟨by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))), b, inf_le_left⟩ ⟨by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))), b, inf_le_left⟩ (F.eq_of_le (by simp) ?_) w)
    have z := r ∅ (by simp)
    simp at e e' z
    linear_combination z + e - e' - r s (by omega) - F.width * rk_sup_add_inf (B ⊓ N k) (B ⊓ s.inf N)

namespace General
variable [C.Wide] (g : General F N m X (mass ψ + a)) (t : General F N m ⊤ F.width) (f : C.Fin ψ)
include g t f

theorem eventually_h1 {n : ℕ} (p : 0 < m) (e : n * m = a) (h : energy C ψ a - a * η < C.defect ψ a (w - comass ψ)) :
    ∀ᶠ k in atTop, F.width * h1 (F.K ψ ⊓ X ⊓ N k) (F.K ψ ⊓ X) w ≤ η * m := by
  by_contra z
  obtain ⟨s, l, rfl⟩ := (Nat.frequently_atTop_iff_infinite.1 (not_eventually.1 z)).exists_subset_card_eq n
  have b := Bdl.inf (F.bundle_kernel_of_finite f) (C.subbundle_of_const g.cut.const)
  have c k := C.subbundle_of_const (t.point k).const
  have h₁ := (sum_h1_le (n := s.card) b c (fun u l => inf_assoc (F.K ψ) .. ▸ ((g u).kernel f (a - u.card * m) (by rw [← e, sub_nonneg]; gcongr)).1) w s le_rfl).trans
    (h1_quot_le (isSubbundlePair_bot (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))))) ⟨by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))), b, inf_le_left⟩ w)
  have h₂ := s.card_nsmul_le_sum _ (η * m) fun k hk => (not_le.1 (l hk)).le
  rw [← Finset.mul_sum, nsmul_eq_mul] at h₂
  subst e
  linarith [(g.cut.kernel f (s.card * m) (by positivity)).2.2 w, mul_le_mul_of_nonneg_left h₁ F.width_pos.le]

omit [C.Wide] in
theorem excess_value_le₂ {Q : L.Sub Unit} (d : Disjoint F.sites G.sites) (o : F.Off P) (l : P ≤ G.K (Z.adj ψ)) (q : On G.sites Q)
    (h : m * rk Q ≤ h0 ⊥ P (mass ψ + a) - h0 ⊥ P (mass ψ + a - m)) (k : ℕ) : exc Q (G.Γ (F.K ψ ⊓ X) ⊔ N k) ≤ exc (F.Γ P) (N k ⊔ Q) :=
  calc _ ≤ exc Q (F.Γ P ⊓ X ⊔ N k) := by
        rw [G.Γ_inf, G.Γ_eq X g.cut.const (On.compl g.cut.on_sites d.symm), Factor.symm d f.1]; exact excess_mono₃ le_rfl (sup_le_sup (inf_le_inf (F.Γ_mono l) le_rfl) le_rfl)
    _ ≤ exc (F.Γ P ⊓ X) (N k ⊔ Q) := by
        rw [← g.cut.rk_Γ o, ← (g.one k).rk_Γ o, ← inf_assoc] at h
        rw [exc, exc, sup_comm Q, sup_assoc, (On.indep (t.point k).on_sites q d).rk_sup]
        refine le_of_mul_le_mul_left ?_ F.width_pos
        linear_combination h - F.width * rk_sup_add_inf (F.Γ P ⊓ X) (N k) +
          mul_le_mul_of_nonneg_left ((le_max_left ..).trans (t.point k).rk_eq.ge) (rk_nonneg Q)
    _ ≤ _ := excess_mono₃ inf_le_left le_rfl

end General
end GaussianFoundations.Rules.Flatness
end
end

-- CurveSquare/Energy.lean
section
noncomputable section
namespace GaussianFoundations.Rules
open Filter Topology MeasureTheory GaussianFoundations.Flow
variable {L : Lin} [World L] {Z : Flow} {C : Square L Z} [C.Wide] {B : L.Sub Unit} {ψ : Z → ℝ} {a a' c w w' : ℝ}
  {β : Type*} {l : Filter β} {f : β → Z → ℝ}

theorem tendsto_mass (p : IsProfile ψ) (q : ∀ᶠ n in l, IsProfile (f n)) (t : Tendsto (fun n => Z.dist₁ (f n) ψ) l (𝓝 0)) :
    Tendsto (fun n => mass (f n)) l (𝓝 (mass ψ)) :=
  tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (by simp) (q.mono fun _ q => abs_integral_sub_le q.2 p.2) t)

theorem tendsto_comass {K : Set Z} (k : IsCompact K) (p : IsProfile ψ) (q : ∀ᶠ n in l, IsProfile (f n) ∧ Function.support (f n) ⊆ K)
    (t : Tendsto (fun n => Z.dist₁ (f n) ψ) l (𝓝 0)) : Tendsto (fun n => comass (f n)) l (𝓝 (comass ψ)) := by
  obtain ⟨c, hc⟩ := (k.union p.3).bddAbove_image Z.continuous_exp.continuousOn
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (by simp) (q.mono fun n q => ?_) (by simpa using t.const_mul c))
  rw [dist_eq_norm, comass, comass, ← integral_sub (q.1.integrable_mul Z.continuous_exp) (p.integrable_mul Z.continuous_exp), dist₁, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((q.1.2.sub p.2).abs.const_mul c) (.of_forall fun σ => ?_)
  by_cases z : f n σ = 0 ∧ ψ σ = 0
  · simp [z]
  rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_pos (Z.exp_pos σ)]; gcongr
  exact hc ⟨σ, (not_and_or.1 z).imp (q.2 ·) (subset_tsupport _ ·), rfl⟩

namespace Square

theorem defect_le_of_tendsto [l.NeBot] (o : IsOpenProfile ψ) (h : ∀ᶠ n in l, IsOpenProfile (f n) ∧ C.defect (f n) a a' ≤ c)
    (t : Tendsto (fun n => Z.dist₁ (f n) ψ) l (𝓝 0)) (t' : Tendsto (fun n => comass (f n)) l (𝓝 (comass ψ))) : C.defect ψ a a' ≤ c := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ, p, k⟩ := C.exists_V_le o (mass ψ + a) (comass ψ + a') hε
  obtain ⟨n, ⟨q, h⟩, d, d'⟩ := (h.and ((t.eventually_le_const p).and (t'.eventually_le_const (lt_add_of_pos_right _ p)))).exists
  have i := o.profile; have j := q.profile
  have : Z.dist₁ (f n) ψ = mass (f n ⊔ ψ) - mass (f n ⊓ ψ) := dist₁_eq j.2 i.2
  have := k (f n) (mass (f n) + a) (comass (f n) + a') q (by linarith [mass_mono (j.inf i) j inf_le_left])
    (by linarith [mass_mono (j.inf i) i inf_le_right, mass_mono j (j.sup i) le_sup_left]) (by linarith)
  unfold defect at *; linarith

theorem fin_of_tendsto [l.NeBot] {K : Set Z} (k : IsCompact K) (o : IsOpenProfile ψ) (h : ∀ᶠ n in l, C.Fin (f n) ∧ C.E (f n) ≤ c ∧ Function.support (f n) ⊆ K)
    (t : Tendsto (fun n => Z.dist₁ (f n) ψ) l (𝓝 0)) : C.Fin ψ ∧ C.E ψ ≤ c :=
  fin_of_defect o fun _ p _ p' => defect_le_of_tendsto o (h.mono fun _ h => ⟨h.1.1, (h.1.defect_le p p').trans h.2.1⟩) t
    (tendsto_comass k o.profile (h.mono fun _ h => ⟨h.1.profile, h.2.2⟩) t)

end Square

namespace Factor
variable (F : Factor C)

theorem ht_Γ_K (h : C.Fin ψ) (k : Bdl B) (l : w ≤ F.width) (o : F.Off B := by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) :
    ht (F.Γ B ⊓ F.K ψ ⊓ F.T w) = ∫ x, ht (F.K ψ ⊓ F.T (x + w)) ∂slopes ⊥ B := by
  have b := F.bundle_kernel_of_finite h; have s := isSubbundlePair_bot k; have p := F.width_pos.ne'
  have neg : ∀ᵐ x ∂slopes ⊥ B, x + w ≤ F.width := ((slopesLe_iff_ae s).1 (slopesLe_bot B)).mono fun _ _ => by linarith
  have int {g : L.Sub Unit → ℝ} (m : Monotone g) : Integrable (fun x => g (F.K ψ ⊓ F.T (x + w))) (slopes ⊥ B) :=
    .of_mem_Icc (g ⊥) (g ⊤) (Monotone.measurable fun _ _ l => m (inf_le_inf_left _ (F.T_mono (by simpa)))).aemeasurable (.of_forall fun _ => ⟨m bot_le, m le_top⟩)
  have i₁ (v : ℝ) := (int rk_strictMono.monotone).const_mul v
  have i₂ v := int (g := fun X => h0 ⊥ X v) fun _ _ l => h0_bot_mono l le_rfl
  refine tendsto_nhds_unique ((tendsto_sub_h0 (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_)))).congr fun v => ?_) (tendsto_integral_filter_of_dominated_convergence (fun _ => ht (F.K ψ))
    (.of_forall fun v => ((i₁ v).sub (i₂ v)).1) ((eventually_ge_atTop 0).mono fun v q => .of_forall fun x => ?_) (integrable_const _)
    (.of_forall fun x => tendsto_sub_h0 (A := F.K ψ ⊓ F.T (x + w)) (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_)))))
  · have e := F.h0_Γ_K 0 h.1 k (·.bundle_kernel_of_finite h.adj) l v
    rw [van_zero, inf_top_eq, map_zero, sub_zero] at e
    rw [integral_sub' (i₁ v) (i₂ v), integral_const_mul]
    refine congrArg₂ (v * · - ·) (mul_left_cancel₀ p ?_) (mul_left_cancel₀ p ?_) <;> rw [← integral_const_mul]
    · rw [F.rk_Γ_K B h.profile l, h0_eq_integral s]; exact integral_congr_ae (neg.mono fun x l => by simp only [F.rk_K_T h.profile l, add_sub_assoc])
    · rw [e]; exact integral_congr_ae (neg.mono fun x l => (F.h0_K_T h.1 l v).symm)
  · dsimp only [Pi.sub_apply]; rw [Real.norm_of_nonneg (sub_nonneg.2 (h0_bot_le' _ q))]
    linarith [le_h0_bot (X := F.K ψ ⊓ F.T (x + w)) (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) le_rfl v, ht_inf_neutral b (F.neutral_T (x + w))]

theorem ht_K_T [C.Flat] (h : C.Fin ψ) (m : mass ψ < w) (l : w ≤ F.width) : F.width * ht (F.K ψ ⊓ F.T w) = (w - mass ψ) * comass ψ + C.E ψ := by
  have := tendsto_nhds_unique (Square.Flat.out h (sub_pos.2 m)) (F.tendsto_defect h.1 (sub_pos.2 m).le (by simpa) (F.bundle_kernel_inf_truncation h (by simpa)).1)
  rw [add_sub_cancel] at this; linarith

theorem finite_of_bundle₂ [C.OneWidth] (o : IsOpenProfile ψ) (m : mass ψ < w) (l : w ≤ F.width) (b : Bdl (F.K ψ ⊓ F.T w)) : C.Fin ψ :=
  Square.OneWidth.out o (sub_pos.2 m) fun a' _ => F.defect_le_ht o (sub_pos.2 m).le (by simpa) (by simpa) a'

end Factor

omit [C.Wide] in
theorem rk_inf_K {ι : Type} (s : Finset ι) (F : ι → Factor C) (d : Pairwise fun i j => Disjoint (F i).sites (F j).sites) {φ : ι → Z → ℝ} {w : ι → ℝ}
    (p : ∀ i, IsProfile (φ i)) (l : ∀ i, w i ≤ (F i).width) {N : L.Sub Unit} (c : C.Const N) (h : ∀ i ∈ s, ∃ A, (F i).Off A ∧ (F i).Γ A = N) :
    rk (N ⊓ s.inf fun i => (F i).K (φ i) ⊓ (F i).T (w i)) = rk (N ⊓ s.inf fun i => (F i).T (w i - mass (φ i))) := by
  classical
  have k {X : L.Sub Unit} (c : C.Const X) := (C.eventually_dom (C.const_alg c)).and (C.val_const c)
  obtain ⟨y, n, k⟩ := ((k c).and (s.eventually_all.2 fun i _ => ((F i).val_K.mono fun _ h => h _ (p i)).and (k ((F i).const_T (w i))))).exists
  have m i h := Class.inf _ (k i h).1.1 (k i h).2.1
  rw [← (C.val y).rk_eq (Class.inf _ n.1 (Class.finsetInf _ m)), (C.val y).map_inf n.1 (Class.finsetInf _ m), n.2, (C.val y).map_finsetInf m,
    s.inf_congr rfl fun i h => by rw [(C.val y).map_inf (k i h).1.1 (k i h).2.1, (k i h).1.2, (k i h).2.2]]
  clear m k n c
  induction s using Finset.induction generalizing N with
  | empty => rfl
  | insert i s new ih =>
    have d' j (m : j ∈ s) : (F j).sites ⊆ (F i).sitesᶜ := (d (ne_of_mem_of_not_mem m new)).subset_compl_right
    rw [s.inf_insert, s.inf_insert, ← inf_assoc N ((F i).T _), ← ih fun j m => ?_]
    · obtain ⟨A, o, rfl⟩ := h i (by simp)
      have c : C.Const (s.inf fun i => (F i).van (C.graph y (φ i)) ⊓ (F i).T (w i)) := by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))
      have o' : On (F i).sitesᶜ (s.inf fun i => (F i).van (C.graph y (φ i)) ⊓ (F i).T (w i)) := by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))
      generalize (s.inf fun i => (F i).van (C.graph y (φ i)) ⊓ (F i).T (w i)) = X at *
      have := (F i).rk_sections (A := A ⊓ X) (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) (l i) (C.graph y (φ i))
      rw [C.degree_graph y (p i), ← (F i).rk_Γ_T (A ⊓ X) ((sub_le_self _ (mass_nonneg (p i))).trans (l i)), Factor.Γ_inf, (F i).Γ_eq X] at this
      convert mul_left_cancel₀ (F i).width_pos.ne' this using 2 <;> ac_rfl
    · obtain ⟨A, o, rfl⟩ := h j (by simp [m])
      have : Disjoint (F j).sites (F i).sites := d (ne_of_mem_of_not_mem m new)
      exact ⟨A ⊓ (F i).T (w i - mass (φ i)), by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_)), by rw [Factor.Γ_inf, (F j).Γ_eq ((F i).T _)]⟩

end GaussianFoundations.Rules
end
end

-- CurveSquare/Cancellation/Rank.lean
section
noncomputable section
namespace GaussianFoundations.Rules.Cancel
open Filter Topology GaussianFoundations.Flow Factor
variable {L : Lin} [World L] {Z : Flow} {C : Square L Z} {F G H : Factor C} {B D X Y : L.Sub Unit} {α φ χ ψ P V₀ V₁ : Z → ℝ} {w w₁ η : ℝ}

theorem rk_Γ_le (H : Factor C) (A) (h : H.Off A := by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) : rk (H.Γ A) ≤ rk A :=
  le_of_mul_le_mul_left ((H.rk_Γ A h).trans_le (h0_bot_le' A H.width_pos.le)) H.width_pos

theorem le_rk_Γ (h : H.Off X) (b : Bdl X) : rk X - rk (H.Γ X) ≤ ht X / H.width := by
  rw [le_div_iff₀' H.width_pos, mul_sub, H.rk_Γ X h]; linarith [le_h0_bot b le_rfl H.width]

theorem exc_le_sections_of_factor (H : Factor C) (b : Bdl X) (b' : Bdl Y) (c : C.Const D) (x : H.Off X := by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) (y : H.Off Y := by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_)))
    (o : On H.sitesᶜ D := by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) : exc (X ⊔ Y) D ≤ exc (H.Γ X ⊔ H.Γ Y) D + (ht X + ht Y) / H.width := by
  have l : (H.Γ X ⊔ H.Γ Y) ⊓ D ≤ H.Γ ((X ⊔ Y) ⊓ D) := by
    rw [Γ_inf, H.Γ_const c o]; exact inf_le_inf_right _ (sup_le (H.Γ_mono le_sup_left) (H.Γ_mono le_sup_right))
  have r := C.const_reg c
  have i := rk_Γ_le H (X ⊓ Y)
  rw [Γ_inf] at i; rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, add_div]
  linarith [rk_mono l, rk_Γ_le H ((X ⊔ Y) ⊓ D), rk_sup_add_inf X Y, rk_sup_add_inf (H.Γ X) (H.Γ Y), le_rk_Γ x b, le_rk_Γ y b']

section
variable (d : Disjoint F.sites G.sites) (d₁ : Disjoint F.sites H.sites) (d₂ : Disjoint G.sites H.sites)
include d d₁ d₂

theorem sections_le (o : IsOpenProfile φ) (k : H.Γ (G.K ψ) ⊓ H.K (Z.adj φ) ≤ B) :
    H.Γ (F.K φ ⊓ F.T w₁ ⊓ (G.K ψ ⊓ G.T w)) ≤ F.Γ (B ⊓ G.T w) ⊓ F.T w₁ := by
  refine le_trans ?_ (inf_le_inf (F.Γ_mono (inf_le_inf k le_rfl)) le_rfl)
  simp only [Γ_inf, Factor.symm d₁ o, H.Γ_eq (F.T w₁), H.Γ_eq (G.T w), F.Γ_eq (H.Γ (G.K ψ)), F.Γ_eq (G.T w)]
  order

theorem excess_sections_le₆ [C.Wide] (f : C.Fin α) (o : IsOpenProfile χ) (m : mass α ≤ w) (l : w ≤ G.width) (l₁ : w₁ ≤ F.width) :
    F.width * exc (F.Γ ((G.K α ⊔ H.K (Z.adj χ)) ⊓ G.T w) ⊓ F.T w₁) (F.Γ (G.K α)) ≤
      h0 (G.K α ⊓ G.T w) (G.T w) (-w) + mass α / G.width * max (w + w₁ - mass χ) 0 := by
  have s := G.subq_K_inf_T (G.bundle_kernel_of_finite f) w
  have le : G.K α ⊓ G.T w ≤ (G.K α ⊔ H.K (Z.adj χ)) ⊓ G.T w := by order
  have k := SmoothingHypothesisPrice.h0_le (A := H.K (Z.adj χ)) C.prices s G.indep G.indep le inf_le_right
    (by rw [inf_sup_indep G.indep G.indep]; order) (-w) (w + w₁)
  have h : h0 ⊥ (H.K (Z.adj χ)) (w + w₁) ≤ max (w + w₁ - mass χ) 0 := h0_bot_le_of fun X b le => by
    have := H.comass_mul_le o.adj b le
    rw [comass_adj] at this
    nlinarith [rk_le_one X, rk_nonneg X, le_max_left (w + w₁ - mass χ) 0, le_max_right (w + w₁ - mass χ) 0]
  replace h := mul_le_mul_of_nonneg_left h (div_nonneg (mass_nonneg f.profile) G.width_pos.le)
  rw [neg_add_cancel_left, G.rk_jets f.profile m l] at k
  have a := h0_subadd' (A := (G.K α ⊔ H.K (Z.adj χ)) ⊓ G.T w) (isSubbundlePair_bot s.1) bot_le w₁
  rw [inf_eq_right.2 le, sup_eq_left.2 le] at a
  rw [excess_eq_rank_sub_rank_inf₂, inf_right_comm, ← Γ_inf, show (G.K α ⊔ H.K (Z.adj χ)) ⊓ G.T w ⊓ G.K α = G.K α ⊓ G.T w by order, mul_sub,
    F.rk_Γ_T (G.K α ⊓ G.T w) l₁, F.rk_Γ_T ((G.K α ⊔ H.K (Z.adj χ)) ⊓ G.T w) l₁]
  linarith

end

variable [C.Wide] [C.Subadditive] (G)

theorem exchange_of_le (f : C.Fin P) (o : IsOpenProfile V₀) (p : 0 < w) (l : w ≤ G.width) (hη : 0 < η) :
    ∀ᶠ α in C.thin, ∀ {F : Factor C}, Disjoint F.sites G.sites → ∀ {R V w₁}, C.Fin R → C.Fin V → V₀ ≤ V → w₁ ≤ F.width → ∀ t,
      F.width * G.width * exc (F.K (R + P) ⊓ F.T w₁ ⊓ (G.K (Z.shift t V) ⊓ G.T w) ⊔ F.K (R + Z.shift t V) ⊓ F.T w₁ ⊓ (G.K P ⊓ G.T w))
        (F.Γ (G.K α)) ≤ mass α * (max (w + w₁ - mass R - mass P - mass V₀) 0 + η) := by
  have q : 0 < η / 3 := by positivity
  obtain ⟨P', iP, mP, -⟩ := f.1.exists_within q
  obtain ⟨V', iV, mV, -⟩ := o.exists_within q
  obtain ⟨δ₁, p₁, leadP⟩ := leading C iP f.1
  obtain ⟨δ₂, p₂, leadV⟩ := leading_shift C iV o
  filter_upwards [C.eventually_diagonal p₁, C.eventually_diagonal p₂, G.jets p l q] with α a₁ a₂ ⟨m, _, jets⟩ F d R V w₁ r v le l₁ t
  have vt := (v.shift t).1
  have rp := (Square.Subadditive.out r f).1
  have rv := (Square.Subadditive.out r vt).1
  have b := Bdl.inf (F.bundle_kernel_inf_truncation rp l₁).1 (G.bundle_kernel_inf_truncation vt l).1
  have b' := Bdl.inf (F.bundle_kernel_inf_truncation rv l₁).1 (G.bundle_kernel_inf_truncation f l).1
  have pF := F.width_pos; have pG := G.width_pos; have pα := a₁.mass_pos
  rw [← le_div_iff₀' (mul_pos pF pG)]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨H, wide, d'⟩ := C.exists_factor (F.countable.union G.countable)
    ((ht (F.K (R + P) ⊓ F.T w₁ ⊓ (G.K (Z.shift t V) ⊓ G.T w)) + ht (F.K (R + Z.shift t V) ⊓ F.T w₁ ⊓ (G.K P ⊓ G.T w))) / ε)
  obtain ⟨d₁, d₂⟩ := Set.disjoint_union_left.1 d'
  refine (exc_le_sections_of_factor H b b' (F.const_Γ (G.K α))).trans (add_le_add ?_ ((div_le_comm₀ hε H.width_pos).1 wide))
  have count := excess_sections_le₆ d d₁ d₂ a₁.fin ((r.1.add iP.isOpen).add (iV.isOpen.shift t)) m l l₁
  rw [← le_div_iff₀' pF] at count
  have anti {φ} (o : IsOpenProfile φ) (h : R + P' + Z.shift t V' ≤ φ) :=
    sup_le_sup_left (H.K_anti ((r.1.add iP.isOpen).add (iV.isOpen.shift t)).adj.profile o.adj.profile (adj_mono h)) (G.K α)
  refine (excess_mono₃ (sup_le (sections_le d d₁ d₂ rp.1 ?_) (sections_le d d₁ d₂ rv.1 ?_)) le_rfl).trans (count.trans ?_)
  · have k := leadV d₂ t a₂.thin .zero rp.1.adj.profile
    simp only [K_zero, inf_top_eq, zero_add, shift_one, ← adj_add] at k
    grw [H.Γ_mono (G.K_anti (o.shift t).profile vt.profile fun _ => le _)]
    exact k.trans (anti (rp.1.add (iV.isOpen.shift t)) (by grw [iP.le f.1]))
  · have k := leadP d₂ a₁.thin .zero rv.1.adj.profile
    simp only [K_zero, inf_top_eq, zero_add, shift_one, ← adj_add] at k
    have : Z.shift t V' ≤ Z.shift t V := fun _ => ((iV.le o).trans le) _
    exact k.trans (anti (rv.1.add iP.isOpen) (by grw [add_right_comm, this]))
  · have : max (w + w₁ - mass (R + P' + Z.shift t V')) 0 ≤ max (w + w₁ - mass R - mass P - mass V₀) 0 + 2 * (η / 3) := by
      rw [mass_add (r.1.add iP.isOpen).profile (iV.isOpen.shift t).profile, mass_add r.profile iP.1, mass_shift]
      exact max_le (by linarith [le_max_left (w + w₁ - mass R - mass P - mass V₀) 0]) (by positivity)
    grw [jets, this]; apply le_of_eq; field_simp; ring

variable (f : C.Fin P) (v : C.Fin V₁) (one : mass V₁ = 1) (m : mass P < w) (l : w ≤ G.width) (hη : 0 < η)
include f v one m l hη

theorem exchange_shift : ∀ᶠ α in C.thin, ∀ {F : Factor C}, Disjoint F.sites G.sites → ∀ {R}, C.Fin R → w + mass R ≤ F.width → ∀ t,
    F.width * G.width * exc (F.K (R + P) ⊓ F.T (w + mass R) ⊓ (G.K (Z.shift t ((w - mass α) • V₁)) ⊓ G.T w) ⊔
      F.K (R + Z.shift t ((w - mass α) • V₁)) ⊓ F.T (w + mass R) ⊓ (G.K P ⊓ G.T w)) (F.Γ (G.K α)) ≤ mass α * (w - mass P + η) := by
  have p := (mass_nonneg f.profile).trans_lt m
  obtain ⟨e, q, k⟩ := exists_between (lt_min p (half_pos hη))
  rw [lt_min_iff] at k
  filter_upwards [exchange_of_le G f (v.1.smul (sub_pos.2 k.1).le) p l (half_pos hη), C.eventually_mass_le q, C.eventually_diagonal q]
    with α h small a F d R r l₁ t
  refine (h d r (v.smul (by linarith : 0 ≤ w - mass α)).1 (fun σ => mul_le_mul_of_nonneg_right (by linarith) (v.1.nonneg σ)) l₁ t).trans
    (mul_le_mul_of_nonneg_left ?_ a.mass_pos.le)
  rw [mass_smul, one, max_eq_left (by linarith)]; linarith

theorem exchange : ∀ᶠ α in C.thin, ∀ {F : Factor C}, Disjoint F.sites G.sites → ∀ {R}, C.Fin R → w + mass R ≤ F.width →
    F.width * G.width * exc (F.K (R + P) ⊓ F.T (w + mass R) ⊓ (G.K ((w - mass α) • V₁) ⊓ G.T w) ⊔
      F.K (R + (w - mass α) • V₁) ⊓ F.T (w + mass R) ⊓ (G.K P ⊓ G.T w)) (F.Γ (G.K α)) ≤ mass α * (w - mass P + η) :=
  (exchange_shift G f v one m l hη).mono fun α h F d R r l₁ => by simpa only [shift_one] using h d r l₁ 1

end GaussianFoundations.Rules.Cancel
end
end

-- CurveSquare/Cancellation/Sections.lean
section
noncomputable section
namespace GaussianFoundations.Rules.Cancel
open Filter Topology GaussianFoundations.Flow Factor
variable {L : Lin} [World L] {Z : Flow} {C : Square L Z} (F G : Factor C) {A A' D M T T' X Y : L.Sub Unit} (J : C.Div) (α ψ R : Z → ℝ) (w : ℝ)
  {V : Z → ℝ} {c v δ η ν : ℝ}

def diag : L.Sub Unit := F.Γ (G.K α ⊓ G.T w) ⊓ F.K R ⊓ F.T (w + mass R)

def first : L.Sub Unit := F.K (R + ψ) ⊓ F.T (w + mass R) ⊓ (G.van J ⊓ G.T w)

def second : L.Sub Unit := F.van J ⊓ F.K R ⊓ F.T (w + mass R) ⊓ (G.K ψ ⊓ G.T w)

def span : L.Sub Unit := first F G J ψ R w ⊔ second F G J ψ R w ⊔ diag F G α R w

variable {F G J α ψ R w}

theorem eventually_add_shift (r : IsProfile R) (p : IsProfile V) : ∀ᶠ t in cocompact Z, R + Z.shift t V = Z.shift t V ⊔ R := by
  filter_upwards [((IsCompact.inv p.compact).mul r.compact).compl_mem_cocompact] with t h
  ext σ
  by_cases e : R σ = 0
  · simp [e, (p.shift t).nonneg]
  have : Z.shift t V σ = 0 := by_contra fun n => h ⟨_, Set.inv_mem_inv.2 (subset_tsupport V n), σ, subset_tsupport R e, by simp⟩
  simp [this, r.nonneg]

theorem freeze (r : IsProfile R) (p : IsProfile V) (h : ∀ t, exc (A ⊓ (G.K (Z.shift t V) ⊓ T) ⊔ F.K (R + Z.shift t V) ⊓ T' ⊓ A') D ≤ c)
    (a : C.Alg A := by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) (a' : C.Alg A' := by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) (t : C.Alg T := by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) (t' : C.Alg T' := by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) (d : C.Alg D := by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) :
    ∀ᶠ y in C.generic, exc (A ⊓ (G.van (C.graph y V) ⊓ T) ⊔ F.van (C.graph y V) ⊓ F.K R ⊓ T' ⊓ A') D ≤ c := by
  have : NoncompactSpace Z := ⟨fun k => noncompact_univ ℝ (by
    simpa [Function.Surjective.range_eq fun s => (⟨Z.real s, by simp⟩ : ∃ z, Z.pos z = s)] using k.image (f := Z.pos) (by (have mathRule0 := @GaussianFoundations.Flow.continuous_pos; fun_prop)))⟩
  have m := (((Mixed.fixed a).inf (.inf (.moved (G.alg_K V)) (.fixed t))).sup
    ((((Mixed.moved (F.alg_K V)).inf (.fixed (F.alg_K R))).inf (.fixed t')).inf (.fixed a'))).sup (.fixed d)
  filter_upwards [C.distant m, F.val_K, G.val_K] with y lim e e'
  rw [← (e V p).2, ← (e' V p).2]
  refine le_of_tendsto (lim.sub_const _) ((eventually_add_shift r p).mono fun u e => ?_)
  simpa only [F.tr_K p, G.tr_K p, e, F.K_sup (p.shift u) r, exc] using h u

theorem h0_le_inf (k : ∀ U, Bdl U → U ≤ Y ⊔ M → ν * rk U ≤ ht U) (b : Bdl M) (l : X ≤ Y ⊓ M) (p : 0 ≤ v) :
    h0 ⊥ Y (ν + v) ≤ h0 ⊥ (Y ⊓ M) (ν + v) + v * (rk Y - rk X) + (ht M - ν * rk M) := h0_bot_le_of fun U u le => by
  have e := excess_mono₃ le (l.trans inf_le_right)
  rw [excess_eq_rank_sub_rank_inf₂, excess_of_ge₂ (l.trans inf_le_left)] at e
  linear_combination le_h0_bot (Bdl.inf u b) (inf_le_inf_right M le) (ν + v) + k _ (Bdl.sup u b) (sup_le_sup_right le M) +
    ht_sup_add_inf u b - ν * rk_sup_add_inf U M + v * e

section
variable (d : Disjoint F.sites G.sites)
include d

theorem diag_eq : diag F G α R w = F.Γ (G.K α) ⊓ (G.T w ⊓ (F.K R ⊓ F.T (w + mass R))) := by
  simp only [diag, Γ_inf, F.Γ_eq (G.T w), inf_assoc]

variable [C.Wide] (a : C.Diagonal δ α) (e : C.degree J = w - mass α)
include a e

theorem meet_left (r : IsProfile R) (l : w + mass R ≤ F.width) : F.Γ (G.K α) ⊓ F.van J ⊓ F.K R ⊓ F.T (w + mass R) = ⊥ := by
  have := F.rk_sections_K (G.K α) J r l
  rw [show w + mass R - C.degree J - mass R = comass α by linarith [a.comass], G.h0_K_comass a.fin.1] at this
  simpa [F.width_pos.ne'] using this

theorem meet_right (l : w ≤ G.width) : F.Γ (G.K α) ⊓ G.van J ⊓ G.T w = ⊥ := by
  have := G.rk_sections (F.reg_K α) (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) l J
  rw [e, sub_sub_cancel, ← a.comass, F.h0_K_comass a.fin.1, Factor.symm d a.fin.1, a.adj] at this
  simpa [G.width_pos.ne'] using this

end

theorem K_add_le (F : Factor C) (r : IsProfile R) (p : IsProfile ψ) : F.K (R + ψ) ≤ F.K R :=
  F.K_anti r (r.add p) (le_add_of_nonneg_right p.nonneg)

variable [C.Wide] (G) (f : C.Fin ψ) (m : mass ψ < w) (l : w ≤ G.width)
include f m l

theorem rk_span_le [C.Subadditive] (v : C.Fin V) (one : mass V = 1) (hη : 0 < η) :
    ∀ᶠ α in C.thin, ∀ {F : Factor C}, Disjoint F.sites G.sites → ∀ {R}, C.Fin R → w + mass R ≤ F.width → ∀ᶠ y in C.generic,
      F.width * G.width * (rk (span F G (C.graph y ((w - mass α) • V)) α ψ R w) - rk (diag F G α R w)) ≤ mass α * (w - mass ψ + η) := by
  filter_upwards [exchange_shift G f v one m l hη, C.eventually_mass_le ((mass_nonneg f.profile).trans_lt m)] with α h small F d R r l₁
  replace h := h d r l₁
  simp only [← le_div_iff₀' (mul_pos F.width_pos G.width_pos)] at h ⊢
  refine (freeze r.profile (v.profile.smul (sub_nonneg.2 small)) h).mono fun y k => le_trans ?_ k
  have := K_add_le F r.profile f.profile
  rw [span, ← exc, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, diag_eq d, first, second]
  refine sub_le_sub_left (rk_mono (le_inf inf_le_left (le_inf inf_le_right (inf_le_of_left_le (sup_le ?_ ?_))))) _ <;> order

theorem h0_span_le (p : 0 ≤ v) (hη : 0 < η) : ∃ θ > 0, ∀ {F : Factor C}, Disjoint F.sites G.sites → ∀ {δ α J R}, C.Diagonal δ α →
    C.degree J = w - mass α → C.Fin R → w + mass R ≤ F.width →
    F.width * G.width * (rk (span F G J α ψ R w) - rk (diag F G α R w)) ≤ mass α * (w - mass ψ + θ) →
    F.width * G.width * (h0 ⊥ (span F G J α ψ R w) (comass R + v) - v * rk (diag F G α R w)) ≤ mass α * (C.V ψ w v + η) + w * C.E R := by
  have pG := G.width_pos
  obtain ⟨b, hb, near⟩ := SmoothingHypothesisPrice.near C.prices (G.K ψ ⊓ G.T w) v (div_pos (half_pos hη) pG)
  obtain ⟨θ, hθ, small⟩ := exists_pos_mul_lt (half_pos hη) (v + b)
  refine ⟨θ, hθ, fun {F} d δ α J R a e r l₁ rank => ?_⟩
  have pF := F.width_pos; have pα := a.mass_pos
  have pw := (mass_nonneg f.profile).trans m.le
  have ex : max (w + mass R - C.degree J - mass R) 0 = mass α := by rw [max_eq_left] <;> linarith
  have K := F.bundle_kernel_inf_truncation r ((sub_le_self _ (C.degree_nonneg J)).trans l₁)
  obtain ⟨bN, hN⟩ := F.ht_van_K J r.1 l₁ K.1
  have rN := (F.rk_van_K J r.profile l₁).trans ex
  replace K := K.2
  rw [← hN, ex] at K
  have le : span F G J α ψ R w ⊔ F.van J ⊓ F.K R ⊓ F.T (w + mass R) ⊓ G.T w ≤ F.K R := by
    have := K_add_le F r.profile f.profile
    simp only [span, first, second, diag, sup_le_iff]; and_intros <;> order
  have meet : span F G J α ψ R w ⊓ (F.van J ⊓ F.K R ⊓ F.T (w + mass R) ⊓ G.T w) ⊓ diag F G α R w = ⊥ := by
    rw [eq_bot_iff, ← meet_left d a e r.profile l₁, diag_eq d]; order
  have zero : h0 ⊥ (F.van J ⊓ F.K R ⊓ F.T (w + mass R)) (comass R) ≤ 0 := (h0_bot_mono (by order) le_rfl).trans (F.h0_K_comass r.1).le
  have o : On F.sites (F.van J ⊓ F.K R ⊓ F.T (w + mass R)) := by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))
  have lX : F.van J ⊓ F.K R ⊓ F.T (w + mass R) ⊓ (G.K ψ ⊓ G.T w) ≤ span F G J α ψ R w := le_sup_of_le_left le_sup_right
  have lD : diag F G α R w ≤ span F G J α ψ R w := le_sup_right
  generalize F.van J ⊓ F.K R ⊓ F.T (w + mass R) = N, span F G J α ψ R w = Y, diag F G α R w = D at *
  replace lX : N ⊓ (G.K ψ ⊓ G.T w) ≤ Y ⊓ (N ⊓ G.T w) := le_inf lX (inf_le_inf_left _ inf_le_right)
  have cut := h0_le_inf (fun U u k => F.comass_mul_le r.1 u (k.trans le)) (Bdl.inf bN (G.neutral_T w).1) lX p
  have ex : exc (Y ⊓ (N ⊓ G.T w)) (G.K ψ ⊓ G.T w) ≤ rk Y - rk D - rk (N ⊓ (G.K ψ ⊓ G.T w)) := by
    have := rk_sup_add_inf (Y ⊓ (N ⊓ G.T w)) D
    rw [meet, rk_bot] at this
    refine (excess_mono₃ le_rfl inf_le_right).trans ((excess_of_ge₂ lX).trans_le ?_)
    linarith [rk_mono (sup_le inf_le_left lD : Y ⊓ (N ⊓ G.T w) ⊔ D ≤ Y)]
  replace near := near (X := Y ⊓ (N ⊓ G.T w)) (isSubbundlePair_bot bN) .bot_left F.indep bot_le (inf_le_of_right_le inf_le_left) (comass R)
  have i : Indep N (G.T w) := F.indep
  rw [rk_bot, bot_sup_eq] at near
  rw [(F.indep : Indep N (G.K ψ ⊓ G.T w)).rk_inf] at cut ex
  rw [i.rk_inf, i.ht_inf bN (G.neutral_T w).1, ht_T] at cut
  have rA := (G.rk_K_T f.profile l).trans (max_eq_left (sub_pos.2 m).le)
  have rT := (G.rk_T l).trans (max_eq_left pw)
  have hA : G.width * (h0 ⊥ (G.K ψ ⊓ G.T w) v + η / 2 / G.width) = C.V ψ w v + η / 2 := by
    rw [mul_add, G.h0_K_T f.1 l, mul_div_cancel₀ _ pG.ne']
  linear_combination F.width * G.width * (cut + near + zero + b * ex) + (v + b) * (rank - congr($rN * $rA)) + congr($rN * $hA) +
    F.width * (ht N - comass R * rk N) * rT + w * (K - comass R * rN) + mass α * small

end GaussianFoundations.Rules.Cancel
end
end

