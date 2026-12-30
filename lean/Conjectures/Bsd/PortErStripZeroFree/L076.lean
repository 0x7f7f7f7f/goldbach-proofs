import Conjectures.Bsd.PortErStripZeroFree.L054
import Conjectures.Bsd.PortErStripZeroFree.L064
import Conjectures.Bsd.PortErStripZeroFree.L073
import Conjectures.Bsd.PortErStripZeroFree.L074

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- Zeros/Binomial/Tower.lean
section
noncomputable section
namespace GaussianFoundations.Zeros.Binom
end GaussianFoundations.Zeros.Binom
section
open GaussianFoundations GaussianFoundations.Zeros.Binom
open Filter Topology GaussianFoundations.Rules
variable {L : Lin} [World L] {Z : Flow} {C : Square L Z} {F₀ F₁ F₂ : GaussianFoundations.Rules.Factor C} {A B P α β γ : Z → ℝ} {X Y N : L.Sub Unit} {M : ℝ}

structure GaussianFoundations.Zeros.Binom.Gentle (C : Square L Z) (A : Z → ℝ) (M : ℝ) : Prop where
  fin : C.Fin A
  mass : Rules.mass A ≤ M
  comass : Rules.comass A ≤ M
  slopes (F : GaussianFoundations.Rules.Factor C) : 2 * M ≤ F.width → SlopesGe 0 ⊥ (F.K A) (-M)

def GaussianFoundations.Zeros.Binom.tower (F₁ F₂ : GaussianFoundations.Rules.Factor C) (A B : Z → ℝ) : L.Sub Unit := F₁.K A ⊔ F₁.Γ (F₂.K B)

def GaussianFoundations.Zeros.Binom.towerDeg (C : Square L Z) (A B : Z → ℝ) (w₁ w₂ : ℝ) : ℝ := Rules.mass B * (w₁ * Rules.comass A + C.E A) + Rules.comass A * (w₂ * Rules.comass B + C.E B)

theorem GaussianFoundations.Zeros.Binom.rk_K_eq_one_sub_mass_div_width (F : GaussianFoundations.Rules.Factor C) (p : IsProfile A) (l : Rules.mass A ≤ F.width) : rk (F.K A) = 1 - Rules.mass A / F.width := by
  have := F.width_pos
  rw [← mul_right_inj' this.ne', F.rk_K p, max_eq_left (sub_nonneg.2 l)]; field_simp

theorem GaussianFoundations.Zeros.Binom.le_h0_self (b : Bdl X) (w : ℝ) : w * rk X - ht X ≤ h0 ⊥ X w := by linarith [le_h0_bot b le_rfl w]

theorem GaussianFoundations.Zeros.Binom.le_mul_excess_kernel (F : GaussianFoundations.Rules.Factor C) (c : C.Const N) (p : IsProfile α) : Rules.mass α * rk N ≤ (F.width + Rules.mass α) * exc N (F.K α) := by
  have k (n : ℕ) : ∃ J, C.degree J = n * Rules.mass α ∧ exc N (F.van J) ≤ n * exc N (F.K α) := by
    induction n with
    | zero => exact ⟨0, by simp [excess_eq_zero₂.2]⟩
    | succ n k =>
      obtain ⟨J, d, l⟩ := k
      obtain ⟨y, a, v, dom, e⟩ := ((F.van_add_graph J).and (F.val_K.and ((C.eventually_dom (C.const_alg c)).and (C.val_const c)))).exists
      refine ⟨J + C.graph y α, by simp [d, C.degree_graph y p, add_mul], ?_⟩
      have := (C.val y).exc_apply_apply dom (v α p).1
      rw [e, (v α p).2] at this
      grw [a α p, excess_inf_le₂, this, l]; simp [add_mul]
  have w := F.width_pos
  rcases (Rules.mass_nonneg p).eq_or_lt with z | m
  · simp [← z, w]
  obtain ⟨J, d, l⟩ := k ⌈F.width / Rules.mass α⌉₊
  have := F.rk_van J
  rw [d, max_eq_right (sub_nonpos.2 ((div_le_iff₀ m).1 (Nat.le_ceil _))), mul_eq_zero_iff_left w.ne', rk_eq_zero] at this
  rw [this, excess_bot₂] at l
  have := exc_nonneg N (F.K α)
  grw [l, Nat.ceil_lt_add_one (by positivity)]; exact le_of_eq (by field_simp)

theorem GaussianFoundations.Zeros.Binom.excess_jets_le₄ (F : GaussianFoundations.Rules.Factor C) {H : ℝ} (x : Bdl X) (y : Bdl Y) (ox : F.Off X) (oy : F.Off Y) (c : C.Const N) (l : N ≤ F.Γ Y)
    (h : F.width * (rk Y - rk N) ≤ H) (p : IsProfile α) :
    F.width * exc (F.Γ X) (N ⊔ F.K α) ≤ Rules.mass α * (exc X Y + (ht X + ht Y + H + Rules.mass α) / F.width) := by
  have w := F.width_pos; have m := Rules.mass_nonneg p
  have a : F.width * exc (F.Γ X) (F.K α) ≤ Rules.mass α * rk X := by
    have := F.rk_Γ_K X p le_rfl
    rw [F.T_width, inf_top_eq] at this
    rw [excess_eq_rank_sub_rank_inf₂]; linarith [F.rk_Γ X, h0_le_add' X (sub_le_self F.width m)]
  have b : exc (F.Γ X) (N ⊔ F.K α) ≤ exc (F.Γ X) (F.K α) - exc (F.Γ X ⊓ N) (F.K α) := by
    refine (excess_mono₃ le_rfl (sup_le_sup_right (inf_le_right (a := F.Γ X)) _)).trans ?_
    simp [exc, ← sup_assoc]
  have d : F.width * rk (X ⊓ Y) - (ht X + ht Y + H) ≤ F.width * rk (F.Γ X ⊓ N) := by
    have := mul_le_mul_of_nonneg_left (excess_inf_right_le (F.Γ Y) N (F.Γ X)) w.le
    rw [excess_of_ge₂ (inf_le_inf_right _ l), excess_of_ge₂ l, ← F.Γ_inf, inf_comm, inf_comm N] at this
    linarith [F.rk_Γ Y, F.rk_Γ (X ⊓ Y), le_h0_self (Bdl.inf x y) F.width, ht_inf_le x y, h0_bot_le y w.le]
  have e := le_mul_excess_kernel F (C.Const.inf (F.const_Γ X) c) p
  have f : F.width * exc (F.Γ X ⊓ N) (F.K α) ≤ Rules.mass α := by refine le_trans (mul_le_mul_of_nonneg_left (excess_mono₃ inf_le_left le_rfl) w.le) ?_; grw [a, rk_le_one, mul_one]
  rw [excess_eq_rank_sub_rank_inf₂ X, ← mul_le_mul_iff_right₀ w, mul_left_comm _ (Rules.mass α), mul_add F.width, mul_div_cancel₀ _ w.ne']
  linear_combination F.width * a + F.width ^ 2 * b + Rules.mass α * d + F.width * e + Rules.mass α * f

variable [C.Wide]

theorem GaussianFoundations.Zeros.Binom.ht_K_le (F : GaussianFoundations.Rules.Factor C) (f : C.Fin A) : ht (F.K A) ≤ (F.width * Rules.comass A + C.E A) / F.width := by
  have := (F.bundle_kernel_inf_truncation f le_rfl).2; have n := Rules.comass_nonneg f.profile
  rw [F.T_width, inf_top_eq] at this
  grw [le_div_iff₀' F.width_pos, this, max_le (sub_le_self _ (Rules.mass_nonneg f.profile)) F.width_pos.le]

theorem GaussianFoundations.Zeros.Binom.h1_K_le (F : GaussianFoundations.Rules.Factor C) (f : C.Fin A) (l : Rules.comass A ≤ M) : F.width * h1 ⊥ (F.K A) M ≤ C.E A := by
  have := (F.bundle_kernel_inf_truncation f le_rfl).2; have w := F.width_pos
  rw [F.T_width, inf_top_eq, ← F.rk_K f.profile] at this
  have e := h0_sub_h1 ⊥ (F.K A) (Rules.comass A)
  rw [F.h0_K_comass f.1, ht_bot, rk_bot] at e
  grw [h1_anti (isSubbundlePair_bot (F.bundle_kernel_of_finite f)) l]; linear_combination this - F.width * e

theorem GaussianFoundations.Zeros.Binom.Gentle.gentle_of_opposite_combs (h : ∀ ε > 0, ∃ Ψ Ψ', Ψ ⊓ Ψ' = A ∧ ∀ Φ ∈ [Ψ, Ψ'], C.Fin Φ ∧ Rules.mass Φ ≤ M ∧ Rules.comass Φ ≤ M ∧ C.E Φ ≤ ε) :
    Gentle C A M := by
  simp only [List.forall_mem_cons] at h
  obtain ⟨Ψ, Ψ', e, ⟨f, m, n, -⟩, ⟨f', -⟩, -⟩ := h 1 one_pos
  have fin : C.Fin A := e ▸ (f.lattice f').2.1
  refine ⟨fin, (Rules.mass_mono fin.profile f.profile (e ▸ inf_le_left)).trans m, (Rules.comass_mono fin.profile f.profile (e ▸ inf_le_left)).trans n, fun F l => ?_⟩
  rw [slopesGe_iff (isSubbundlePair_bot (F.bundle_kernel_of_finite fin)), neg_neg]
  refine nonpos_of_mul_nonpos_right (le_of_forall_gt_imp_ge_of_dense fun ε hε => ?_) F.width_pos
  obtain ⟨Ψ, Ψ', rfl, ⟨f, m, n, e⟩, ⟨f', m', n', e'⟩, -⟩ := h (ε / 2) (by positivity)
  rw [F.K_inf f.profile f'.profile (by linarith [Rules.mass_sup_add_inf f.profile f'.profile, Rules.mass_nonneg fin.profile])]
  have := mul_le_mul_of_nonneg_left (h1_sup_sup (isSubbundlePair_bot (F.bundle_kernel_of_finite f)) (isSubbundlePair_bot (F.bundle_kernel_of_finite f')) M) F.width_pos.le
  rw [sup_idem] at this; linarith [h1_K_le F f n, h1_K_le F f' n']

theorem GaussianFoundations.Zeros.Binom.Gentle.corank_tower_eq_mul (b : Gentle C B M) (d : Disjoint F₁.sites F₂.sites) (w₁ : 2 * M ≤ F₁.width) (w₂ : 2 * M ≤ F₂.width)
    (p : IsProfile A) (m : Rules.mass A ≤ M) : 1 - rk (tower F₁ F₂ A B) = (1 - rk (F₁.K A)) * (1 - rk (F₂.K B)) := by
  have n := Rules.mass_nonneg p
  have s {w} := (b.slopes F₂ w₂).h0_eq (isSubbundlePair_bot (F₂.bundle_kernel_of_finite b.fin)) (w := w)
  have e := F₁.rk_Γ_K (F₂.K B) p le_rfl; have f := F₁.rk_Γ (F₂.K B); have k := F₁.rk_K p
  rw [s (by linarith)] at e f; rw [F₁.T_width, inf_top_eq, inf_comm] at e
  rw [max_eq_left (by linarith)] at k; rw [rk_bot] at e f
  rw [← mul_right_inj' F₁.width_pos.ne', tower]
  linear_combination e - f - rk (F₂.K B) * k - F₁.width * rk_sup_add_inf (F₁.K A) (F₁.Γ (F₂.K B))

structure GaussianFoundations.Zeros.Binom.Tower (F₁ F₂ : GaussianFoundations.Rules.Factor C) (A B : Z → ℝ) (M : ℝ) : Prop where
  left : Gentle C (Z.adj A) M
  right : Gentle C B M
  apart : Disjoint F₁.sites F₂.sites
  wide₁ : 2 * M ≤ F₁.width
  wide₂ : 2 * M ≤ F₂.width

namespace GaussianFoundations.Zeros.Binom.Tower
end GaussianFoundations.Zeros.Binom.Tower
section
open GaussianFoundations GaussianFoundations.Zeros.Binom GaussianFoundations.Zeros.Binom.Tower
variable (T : Tower F₁ F₂ A B M)
include T

theorem GaussianFoundations.Zeros.Binom.Tower.fin : C.Fin A := by simpa using T.left.fin.adj
theorem GaussianFoundations.Zeros.Binom.Tower.isBundle_tower : Bdl (tower F₁ F₂ A B) := Bdl.sup (F₁.bundle_kernel_of_finite T.fin) (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_)))

theorem GaussianFoundations.Zeros.Binom.Tower.corank_tower_eq : 1 - rk (tower F₁ F₂ A B) = Rules.mass A / F₁.width * (Rules.mass B / F₂.width) := by
  have a : Rules.mass A ≤ M := by simpa using T.left.comass
  have := Rules.mass_nonneg T.fin.profile
  rw [T.right.corank_tower_eq_mul T.apart T.wide₁ T.wide₂ T.fin.profile a, rk_K_eq_one_sub_mass_div_width F₁ T.fin.profile (by linarith [T.wide₁]),
    rk_K_eq_one_sub_mass_div_width F₂ T.right.fin.profile (by linarith [T.wide₂, T.right.mass])]; ring

theorem GaussianFoundations.Zeros.Binom.Tower.sections (d₁ : Disjoint F₁.sites F₀.sites) (d₂ : Disjoint F₂.sites F₀.sites) (w : 2 * M ≤ F₀.width) :
    let N := F₁.Γ (F₀.K (Z.adj A)) ⊔ F₁.Γ (F₂.K B)
    N = F₁.Γ (F₀.K (Z.adj A) ⊔ F₂.K B) ∧ N ≤ F₀.Γ (tower F₁ F₂ A B) ∧
      F₀.width * (rk (tower F₁ F₂ A B) - rk N) ≤ towerDeg C A B F₁.width F₂.width / (F₁.width * F₂.width) := by
  intro N
  have := T.apart; have := F₀.width_pos; have w₁ := F₁.width_pos; have := F₂.width_pos
  have x := F₀.bundle_kernel_of_finite T.left.fin; have y := F₂.bundle_kernel_of_finite T.right.fin
  have i : Indep (F₀.K (Z.adj A)) (F₂.K B) := F₀.indep
  have a := T.left.slopes F₀ w; have b := T.right.slopes F₂ T.wide₂
  have r : h0 ⊥ (F₀.K (Z.adj A) ⊔ F₂.K B) F₁.width ≤ F₁.width * rk N := by
    have z := ((adds_sub_sub x y i).ge a b).h1_eq (isSubbundlePair_bot (Bdl.inf x y)) (w := F₁.width) (by linarith [T.wide₁])
    have s := h1_sup_sup (isSubbundlePair_bot x) (isSubbundlePair_bot y) F₁.width
    rw [eq_sub_of_add_eq (rk_sup_add_inf _ _), ← F₁.Γ_inf, mul_sub, mul_add, F₁.rk_Γ (F₀.K _), F₁.rk_Γ (F₂.K _), F₁.rk_Γ (F₀.K _ ⊓ F₂.K _)]
    simp only [fun (X : L.Sub Unit) w => eq_add_of_sub_eq (h0_sub_h1 ⊥ X w), z, i.rk_inf, i.rk_sup, i.ht_inf x y, i.ht_sup x y, sup_idem] at s ⊢
    linarith
  refine ⟨F₁.eq_of_le (sup_le (F₁.Γ_mono le_sup_left) (F₁.Γ_mono le_sup_right)) (by rwa [F₁.rk_Γ (F₀.K _ ⊔ F₂.K _)]),
    sup_le ((Factor.symm d₁ T.fin.1).ge.trans (F₀.Γ_mono le_sup_left)) ((F₀.Γ_eq (F₁.Γ (F₂.K B))).ge.trans (F₀.Γ_mono le_sup_right)), ?_⟩
  have := Rules.mass_nonneg T.right.fin.profile; have := Rules.comass_nonneg T.fin.profile
  replace r := (div_le_iff₀' w₁).2 ((le_h0_self (Bdl.sup x y) _).trans r)
  rw [i.rk_sup, i.ht_sup x y, rk_K_eq_one_sub_mass_div_width F₀ T.left.fin.profile (by linarith [T.left.mass, T.right.mass]),
    rk_K_eq_one_sub_mass_div_width F₂ T.right.fin.profile (by linarith [T.wide₂, T.right.mass]), sub_sub_cancel, sub_sub_cancel, Rules.mass_adj] at r
  rw [← sub_sub_cancel 1 (rk (tower ..)), T.corank_tower_eq]
  grw [← r, ht_K_le F₀ T.left.fin, ht_K_le F₂ T.right.fin, Rules.comass_adj, Square.E_adj T.fin.1, towerDeg]
  exact le_of_eq (by field_simp; ring)

omit T in
theorem GaussianFoundations.Zeros.Binom.exists_third (F₁ F₂ : GaussianFoundations.Rules.Factor C) {p : ℝ → Prop} (h : ∀ᶠ w in atTop, p w) :
    ∃ F₀ : GaussianFoundations.Rules.Factor C, Disjoint F₁.sites F₀.sites ∧ Disjoint F₂.sites F₀.sites ∧ p F₀.width := by
  obtain ⟨w, h⟩ := eventually_atTop.1 h
  obtain ⟨F₀, l, d⟩ := C.exists_factor (F₁.countable.union F₂.countable) w
  exact ⟨F₀, d.mono_left le_sup_left, d.mono_left le_sup_right, h _ l⟩

theorem GaussianFoundations.Zeros.Binom.Tower.ht_le : ht (tower F₁ F₂ A B) ≤ towerDeg C A B F₁.width F₂.width / (F₁.width * F₂.width) := by
  by_contra! h
  obtain ⟨F₀, d₁, d₂, w, k⟩ := exists_third F₁ F₂ ((eventually_ge_atTop (2 * M)).and ((tendsto_sub_h0 T.isBundle_tower).eventually_const_lt h))
  obtain ⟨-, l, r⟩ := T.sections d₁ d₂ w
  linarith [mul_le_mul_of_nonneg_left (rk_mono l) F₀.width_pos.le, F₀.rk_Γ (tower F₁ F₂ A B) (by unfold tower; (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_)))]

theorem GaussianFoundations.Zeros.Binom.Tower.K_le (f : C.Fin P) (fits : Fits C.box P B (Z.adj A)) : F₂.K P ≤ tower F₁ F₂ A B := by
  refine excess_eq_zero₂.1 (le_antisymm (le_of_not_gt fun h => ?_) (exc_nonneg ..))
  obtain ⟨F₀, d₁, d₂, w, k⟩ := exists_third F₁ F₂ ((eventually_ge_atTop (2 * M)).and ((tendsto_id.atTop_mul_const h).eventually_gt_atTop (ht (F₂.K P))))
  obtain ⟨e, l, -⟩ := T.sections d₁ d₂ w
  have := T.apart
  have t := F₁.Γ_mono (Factor.triangle d₂ f.1 T.right.fin.profile T.left.fin.profile fits .zero .zero)
  simp only [Factor.K_zero, inf_top_eq, zero_add] at t
  rw [F₁.Γ_eq (F₀.Γ (F₂.K P)), sup_comm, ← e] at t
  have r := F₀.rk_Γ (F₂.K P ⊓ tower F₁ F₂ A B) (by unfold tower; (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_)))
  rw [F₀.Γ_inf, inf_of_le_left (t.trans l), F₀.rk_Γ (F₂.K P)] at r
  rw [excess_eq_rank_sub_rank_inf₂, id] at k
  linarith [le_h0_self (F₂.bundle_kernel_of_finite f) F₀.width, h0_bot_le' (F₂.K P ⊓ tower F₁ F₂ A B) F₀.width_pos.le]

theorem GaussianFoundations.Zeros.Binom.Tower.excess_box_le₂ (d₁ : Disjoint F₁.sites F₀.sites) (d₂ : Disjoint F₂.sites F₀.sites) (w : 2 * M ≤ F₀.width) (f : C.Fin P)
    (a : IsProfile α) (b : IsProfile β) (c : IsProfile γ) (fa : Fits C.box (Z.adj A) α γ) (fb : Fits C.box B β γ) :
    F₀.width * (exc (F₀.Γ (F₂.K P)) (F₀.K α ⊔ F₂.K β) * (1 - rk (F₁.K γ))) ≤ Rules.mass α * (exc (F₂.K P) (tower F₁ F₂ A B) +
      ((F₂.width * Rules.comass P + C.E P) / F₂.width + 2 * (towerDeg C A B F₁.width F₂.width / (F₁.width * F₂.width)) + Rules.mass α) / F₀.width) := by
  obtain ⟨-, l, r⟩ := T.sections d₁ d₂ w
  have := T.apart; have := F₀.width_pos; have := Rules.mass_nonneg a
  have k := excess_jets_le₄ F₀ (F₂.bundle_kernel_of_finite f) T.isBundle_tower (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) (by unfold tower; (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) l r a
  grw [T.ht_le, ht_K_le F₂ f, add_assoc (_ / _), ← two_mul] at k
  refine le_trans (mul_le_mul_of_nonneg_left ?_ F₀.width_pos.le) k
  have s := Factor.triangle d₁.symm T.left.fin.1 a c fa .zero .zero
  have t := Factor.triangle T.apart.symm T.right.fin.1 b c fb .zero .zero
  simp only [Factor.K_zero, inf_top_eq, zero_add] at s t
  rw [← excess_sup_pow₂ (F₁.indep' (A := F₀.Γ (F₂.K P)) (B := F₁.K γ)) (F₁.indep' (A := F₀.K α ⊔ F₂.K β) (B := F₁.K γ)),
    show (F₁.K γ).pow Unit = F₁.K γ by apply GaussianFoundations.Lin.Sub.ext; intro; simp]
  grw [excess_sup_le₂, excess_eq_zero₂.2 le_sup_right, add_zero]
  exact excess_mono₃ le_rfl (by grw [s, t]; order)

end

theorem GaussianFoundations.Zeros.Binom.eventually_h1 [C.Flat] (f : C.Fin P) {w ε : ℝ} (l : Rules.mass P < w) (p : 0 < ε) :
    ∀ᶠ w₀ in atTop, ∀ F : GaussianFoundations.Rules.Factor C, F.width = w₀ → F.width * h1 ⊥ (F.K (Z.adj P)) w ≤ ε := by
  filter_upwards [((Square.Flat.out f (sub_pos.2 l)).comp (tendsto_atTop_add_const_left _ (-Rules.comass P) tendsto_id)).eventually_const_lt
    (sub_lt_self _ p), eventually_ge_atTop (Rules.comass P)]
  rintro _ k m F rfl
  have e := F.defect_eq f.adj.1 (sub_nonneg.2 m) (by simp) (w - Rules.mass P)
  have h := (F.bundle_kernel_inf_truncation f.adj le_rfl).2
  simp only [Square.defect_adj f.1, Square.E_adj f.1, Rules.mass_adj, Rules.comass_adj, add_sub_cancel, F.T_width, inf_top_eq, max_eq_left (sub_nonneg.2 m),
    Function.comp_apply, id, neg_add_eq_sub] at e h k
  linarith

theorem GaussianFoundations.Zeros.Binom.integral_box_le [C.Flat] [C.Sharp] {w : ℕ} {x : ℝ} (ga : Gentle C (Z.adj A) M) (gb : Gentle C B M) (f : C.Fin P) (k : Continuous P)
    (a : IsProfile α) (b : IsProfile β) (c : IsProfile γ) (fa : Fits C.box (Z.adj A) α γ) (fb : Fits C.box B β γ)
    (wide : 2 * M ≤ w) (mb : Rules.mass P < w - Rules.mass β) (mc : Rules.mass γ ≤ w)
    (h : ∀ F₁ F₂ : GaussianFoundations.Rules.Factor C, F₁.width = w → F₂.width = w → Tower F₁ F₂ A B M → exc (F₂.K P) (tower F₁ F₂ A B) ≤ x / w ^ 2) :
    Rules.mass γ * (∫ σ, Z.exp σ * ∫ ϑ, C.box (Z.adj P σ) (α (σ * ϑ)) ((Z.exp σ)⁻¹ * β ϑ)) ≤ Rules.mass α * x := by
  have := Rules.mass_nonneg a; have m := Rules.mass_nonneg c
  have pos : (0 : ℝ) < w := by linarith [Rules.mass_nonneg f.profile, Rules.mass_nonneg b]
  refine ge_of_tendsto (x := 𝓝[>] 0) (f := fun ε => Rules.mass α * (x + w ^ 2 * ε) + 2 * Rules.mass γ * ε)
    (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))) (eventually_nhdsWithin_of_forall fun ε (p : 0 < ε) => ?_)
  obtain ⟨w₀, large⟩ := eventually_atTop.1 ((eventually_h1 f mb p).and ((eventually_ge_atTop (2 * M)).and
    ((tendsto_id.const_div_atTop ((w * Rules.comass P + C.E P) / w + 2 * (towerDeg C A B w w / (w * w)) + Rules.mass α)).eventually_le_const p)))
  obtain ⟨F₀, l, sharp⟩ := Square.Sharp.out f.adj (continuous_adj k) a b ε p w₀
  obtain ⟨small, l, err⟩ := large _ l
  obtain ⟨F₁, w₁, d₁⟩ := C.exists_factor_eq F₀.countable (Nat.cast_pos.1 pos)
  obtain ⟨F₂, w₂, d⟩ := C.exists_factor_eq (F₀.countable.union F₁.countable) (Nat.cast_pos.1 pos)
  obtain ⟨d₂, d⟩ := Set.disjoint_union_left.1 d
  have T : Tower F₁ F₂ A B M := ⟨ga, gb, d, w₁ ▸ wide, w₂ ▸ wide⟩
  have box := T.excess_box_le₂ d₁.symm d₂.symm l f a b c fa fb
  rw [id] at err
  grw [h F₁ F₂ w₁ w₂ T, rk_K_eq_one_sub_mass_div_width F₁ c (w₁ ▸ mc), w₁, w₂, err, Factor.symm d₂.symm f.1] at box
  have const := F₂.const_Γ (F₀.K (Z.adj P))
  obtain ⟨y, s, v₀, v₂, dom, e⟩ := (sharp.and_eventually (F₀.val_K.and (F₂.val_K.and ((C.eventually_dom (C.const_alg const)).and (C.val_const const))))).exists
  rw [← (C.val y).exc_apply_apply dom ((C.dom y).sup (v₀ α a).1 (v₂ β b).1), e, PHom.map_sup _ (v₀ α a).1 (v₂ β b).1, (v₀ α a).2, (v₂ β b).2] at box
  have len := F₂.length_le_excess (F₀.reg_K _) (F₀.bundle_kernel_of_finite f.adj) (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) (F₀.const_van (C.graph y α)) (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) (C.graph y β)
  rw [C.degree_graph y b, w₂] at len
  have := F₀.width_pos
  field_simp at box
  linear_combination box + Rules.mass γ * s + Rules.mass γ * F₀.width * len + Rules.mass γ * small F₀ rfl

end
end
end

-- LargeExtensions/TiltTwistApproximation.lean
section
noncomputable section
namespace GaussianFoundations.Collect
open Lin.Sub Filter Topology Probe
variable {L : Lin} {ι : Type} [Finite ι] {A X Y : L.Sub ι}

def lift (A X : L.Sub ι) : L.Sub (ι ⊕ ι) := X.comap .fst ⊓ A.comap (.snd - .fst)

theorem lift_eq_map (A X : L.Sub ι) : lift A X = (X.prod A).map (.pair .fst (.fst + .snd)) := by
  refine le_antisymm (fun x h => mem_map.2 ⟨(Mat.pair .fst (.snd - .fst)).app x, ?_, ?_⟩) (map_le_iff.2 fun x h => ?_)
  · simpa [lift, Pi.sub_def] using h
  · simp [funext_iff]
  · simpa [lift, Pi.sub_def] using h

theorem lift_inf (A X Y : L.Sub ι) : lift A (X ⊓ Y) = lift A X ⊓ lift A Y := inf_inf_distrib_right (X.comap .fst) (Y.comap .fst) _
theorem lift_mono (A : L.Sub ι) (h : X ≤ Y) : lift A X ≤ lift A Y := inf_le_inf_right _ (comap_mono _ h)
@[simp] theorem map_lift {K : Lin} (φ : Hom L K) (A X : L.Sub ι) : φ (lift A X) = lift (φ A) (φ X) := by simp [lift]

theorem lift_of_le (h : X ≤ A) : lift A X = X.prod A := Lin.Sub.ext fun _ => and_congr_right fun m => by
  simpa [sub_eq_add_neg] using add_mem_cancel_right (neg_mem (h m))

theorem map_fst_lift (A X : L.Sub ι) : (lift A X).map .fst = X :=
  le_antisymm (map_le_iff.2 inf_le_left) fun x h => mem_map.2 ⟨Sum.elim x x, by simpa [lift]⟩

theorem lift_map_fst {Z} (l : lift A X ≤ Z) (l' : Z ≤ lift A Y) : lift A (Z.map .fst) = Z := by
  rw [lift, Lin.Sub.comap_map, sup_inf_assoc_of_le _ (l'.trans inf_le_right)]
  exact sup_eq_left.2 ((lift_mono A bot_le).trans l)

variable [World L]

@[simp] theorem rk_lift (A X : L.Sub ι) : rk (lift A X) = rk X + rk A := by
  rw [lift_eq_map, rk_map_eq (by simp +contextual [funext_iff]), rk_prod]

@[simp] theorem excess_lift₂ (A X Y : L.Sub ι) : exc (lift A X) (lift A Y) = exc X Y := by simp [excess_eq_rank_sub_rank_inf₂, ← lift_inf]

theorem lift_sup (A X Y : L.Sub ι) : lift A (X ⊔ Y) = lift A X ⊔ lift A Y :=
  .symm <| eq_of_le_of_rk_le (sup_le (lift_mono A le_sup_left) (lift_mono A le_sup_right)) <| by
    have := excess_lift₂ A X Y
    simp only [exc, rk_lift] at this ⊢; linarith

variable (D : ι → L.Div) {U V : L.Div}

def len (V : L.Div) (A X : L.Sub ι) : ℝ := vol (Sum.elim D D) (lift A X) - vol (Sum.elim D (D · + -V)) (lift A X) - ddeg V * rk A

theorem deg_lift (V : L.Div) (a : Bdl A) (x : Bdl X) :
    deg (Sum.elim D (D · + -V)) (lift A X) = deg D X - len D V A X + (deg D A - ddeg V * rk A) := by
  have := deg_map_eq (D := Sum.elim D D) (.pair .fst (.add .fst .snd)) (.pair .fst (.sub .snd .fst)) (Bdl.prod x a) (by simp [funext_iff])
  rw [← lift_eq_map, deg_prod _ _ x a] at this
  simp only [deg, len] at this ⊢; linarith

private theorem gain (p : 0 ≤ V) (Z Z' : L.Sub (ι ⊕ ι)) :
    vol (Sum.elim D D) Z - vol (Sum.elim D (D · + -V)) Z - (vol (Sum.elim D D) Z' - vol (Sum.elim D (D · + -V)) Z') ≤ ddeg V * exc Z Z' :=
  (vol_sub_sub_le (U := 0) (V := V) (by simp [p]) (by simp [p]) Z Z').trans (by simp)

theorem len_le_add (p : 0 ≤ V) (A X Y : L.Sub ι) : len D V A X ≤ len D V A Y + ddeg V * exc X Y := by
  unfold len; linarith [excess_lift₂ A X Y ▸ gain D p (lift A X) (lift A Y)]

theorem len_of_le (h : X ≤ A) : len D V A X = 0 := by simp [len, lift_of_le h, vol_prod, vol_add_const, mul_comm]
theorem len_le (p : 0 ≤ V) (A X : L.Sub ι) : len D V A X ≤ ddeg V * exc X A := by simpa [len_of_le] using len_le_add D p A X A
theorem len_nonneg (p : 0 ≤ V) (A X : L.Sub ι) : 0 ≤ len D V A X := by simpa [len_of_le, excess_eq_zero₂.2 bot_le] using len_le_add D p A ⊥ X

theorem len_sup (p : 0 ≤ V) (A X : L.Sub ι) : len D V A (X ⊔ A) = ddeg V * exc X A := by
  refine le_antisymm (by simpa [exc] using len_le D p A (X ⊔ A)) ?_
  have := gain D p ((X ⊔ A).map (.pair (1 : Mat ι ι) 1)) (lift A (X ⊔ A))
  rw [vol_diag, vol_diag, inf_idem, inf_eq_right.2 (fun i => by simpa), vol_add_const, map_neg,
    excess_eq_zero₂.2 (map_le_iff.2 fun x h => by simpa [lift])] at this
  unfold len exc; linarith

theorem len_add (p : 0 ≤ U) (q : 0 ≤ V) (d : U ⊓ V = 0) (A X : L.Sub ι) : len D (U + V) A X = len D U A X + len D V A X := by
  have e (E : ι → L.Div) V : Sum.elim D E + Sum.elim (fun _ => 0) (fun _ => -V) = Sum.elim D (E · + -V) := by simp [funext_iff]
  have l {V : L.Div} (p : 0 ≤ V) : ∀ i : ι ⊕ ι, |Sum.elim (fun _ => 0) (fun _ => -V) i| ≤ V := by simp [p, abs_of_nonneg]
  have := vol_local (Sum.elim D D) (l p) (l q) d (lift A X)
  simp only [e] at this
  simp only [len, neg_add, map_add, ← add_assoc]; linarith

theorem len_sum {V : ℕ → L.Div} (p : ∀ i, 0 ≤ V i) (d : Pairwise fun i j => V i ⊓ V j = 0) (s : Finset ℕ) (A X : L.Sub ι) :
    len D (∑ i ∈ s, V i) A X = ∑ i ∈ s, len D (V i) A X := by
  induction s using Finset.cons_induction with
  | empty => simp [len]
  | cons i s n h =>
    rw [Finset.sum_cons, Finset.sum_cons, ← h]
    exact len_add D (p i) (s.sum_nonneg fun i _ => p i) (by simpa using sum_inf_sum (s := {i}) (t := s) p p fun a _ b _ => d (by grind)) ..

theorem exists_divisor (π : PrimeDivisors L ℕ) (S : Super (L.Sub ι)) (bdl : ∀ X, S.P X → Bdl X)
    (super : ∀ X Y, S.P X → S.P Y → deg D (X ⊔ Y) + deg D (X ⊓ Y) - deg D X - deg D Y ≤ S.d (X ⊔ Y) + S.d (X ⊓ Y) - S.d X - S.d Y)
    (a : Bdl A) (b : ℝ) {ε : ℝ} (e : 0 < ε) :
    ∃ V, 0 ≤ V ∧ ddeg V = |b| ∧ ∀ w X, S.P X → S.d X - len D V A X + w * rk X ≤ (S.price A b).H w + ε := by
  obtain rfl | hb := eq_or_ne b 0
  · exact ⟨0, le_rfl, by simp, fun w X x => le_add_of_le_of_nonneg (by simpa [len, Super.price, Super.subContinuous] using (S.price A 0).le_H x w) e.le⟩
  obtain ⟨n, hn, k⟩ := S.width_steps_sum_le A (abs_pos.2 hb) e
  obtain ⟨V, p, d, c⟩ : ∃ V : ℕ → L.Div, (∀ i, 0 ≤ V i) ∧ (Pairwise fun i j => V i ⊓ V j = 0) ∧ ∀ i, ddeg (V i) = |b| / n :=
    have p : 0 ≤ |b| / n := by positivity
    ⟨fun i => (|b| / n) • π.div i, fun i => smul_nonneg p (π.div_nonneg i), fun _ _ h => smul_inf_smul p p (π.div_inf h), by simp [π.divisorDegree_div]⟩
  have key (s : Finset ℕ) {X Y : L.Sub ι} (x : Bdl X) (y : Bdl Y) :
      ∑ i ∈ s, (len D (V i) A (X ⊔ Y) + len D (V i) A (X ⊓ Y) - len D (V i) A X - len D (V i) A Y) ≤ deg D (X ⊔ Y) + deg D (X ⊓ Y) - deg D X - deg D Y := by
    have := deg_sup_add_inf (Sum.elim D (D · + -∑ i ∈ s, V i)) (X := lift A X) (Y := lift A Y) (by unfold lift; (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) (by unfold lift; (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))))
    simp only [← lift_sup, ← lift_inf, deg_lift, a, x, y, Bdl.sup x y, Bdl.inf x y] at this
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← len_sum D p d]; linarith
  obtain ⟨s, rfl, h⟩ := k (fun i => len D (V i) A) (fun i => len_nonneg D (p i) A) (fun i => c i ▸ len_le_add D (p i) A) (fun X x => by
    have : Summable fun i => |b| / n * exc X A - len D (V i) A X := summable_of_sum_le (fun i => sub_nonneg.2 (c i ▸ len_le D (p i) A X))
      fun s => le_of_eq_of_le (s.sum_congr rfl fun i _ => by simp [len_sup, len_of_le, p, c]) (key s (bdl X x) a)
    simpa using this.tendsto_atTop_zero.const_sub (|b| / n * exc X A)) fun s X Y x y => (key s (bdl X x) (bdl Y y)).trans (super X Y x y)
  refine ⟨∑ i ∈ s, V i, s.sum_nonneg fun i _ => p i, by simp [c]; field_simp, ?_⟩
  simpa only [len_sum D p d, Super.price, abs_abs] using h

end GaussianFoundations.Collect
end
end

-- LargeExtensions/TiltedSlopes.lean
section
noncomputable section
namespace GaussianFoundations
open Lin.Sub Collect Limit
variable {L L' : Lin} [World L] [World L'] {ι P : Type} [Finite ι] [Infinite P] {D : ι → L.Div} {Y' Y : L.Sub ι} {w m : ℝ}

def PrimeDivisors.sequence (π : PrimeDivisors L P) : PrimeDivisors L ℕ :=
  ⟨π.div ∘ Infinite.natEmbedding P, fun _ => π.div_nonneg _, fun _ => π.divisorDegree_div _, fun h => π.div_inf (by simpa)⟩

def Collect.between (D : ι → L.Div) (b : Bdl Y') (l : Y' ≤ Y) : Super (L.Sub ι) where
  P X := Bdl X ∧ Y' ≤ X ∧ X ≤ Y
  d := deg D
  nonempty := ⟨_, b, le_rfl, l⟩
  sup h k := ⟨Bdl.sup h.1 k.1, le_sup_of_le_left h.2.1, sup_le h.2.2 k.2.2⟩
  inf h k := ⟨Bdl.inf h.1 k.1, le_inf h.2.1 k.2.1, inf_le_of_left_le h.2.2⟩
  super h k := deg_sup_add_inf D h.1 k.1
  bounded := have := Fintype.ofFinite ι
    ⟨∑ i, ddeg |D i|, fun X h => (deg_le_vol D h.1).trans (by simpa using le_of_abs_le (abs_vol_sub_vol_le_sum 0 D X))⟩
  closed c := by convert (isClosed_le_deg D c).inter (isClosed_Icc (a := Y') (b := Y)) using 1; exact Set.ext fun _ => and_right_comm

namespace WeakExt
variable (φ : WeakExt L L')

theorem div_inf (U V : L.Div) : φ.div (U ⊓ V) = φ.div U ⊓ φ.div V := by rw [← neg_inj, ← map_neg, neg_inf, neg_inf, div_sup, map_neg, map_neg]

@[simp] theorem distAt_eq (V : L.Div) (X Y : L.Sub ι) : distAt (φ.div V) (φ X) (φ Y) = distAt V X Y := by
  simp only [distAt, lenAt, ← φ.vol_eq, φ.divisorDegree_div, Emb.rk_eq, Hom.map_map, Lax.map_prod]
  congr; ext1 (i | i) <;> simp

def primes {P : Type} (D : PrimeDivisors L P) : PrimeDivisors L' P :=
  ⟨fun p => φ.div (D.div p), fun p => by simpa [D.div_nonneg] using φ.div_sup 0 (D.div p), fun p => (φ.divisorDegree_div _).trans (D.divisorDegree_div p),
    fun h => by rw [← div_inf, D.div_inf h, map_zero]⟩

def KeepsSlopes : Prop := ∀ ⦃ι : Type⦄ [Finite ι] ⦃D w m⦄ ⦃Y' Y : L.Sub ι⦄, Bdl Y' → Bdl Y → Y' ≤ Y →
  (∀ X, Bdl X → Y' ≤ X → X ≤ Y → deg D X + w * rk X ≤ m) → ∀ X, Bdl X → φ Y' ≤ X → X ≤ φ Y → deg (fun i => φ.div (D i)) X + w * rk X ≤ m

def Keeps : Prop := ∀ ⦃ι : Type⦄ [Finite ι] ⦃D w a m⦄ ⦃R' R : L.Sub ι⦄, 0 ≤ a → Bound D w a R' R m → Bound (fun i => φ.div (D i)) w a (φ R') (φ R) m

variable {φ}

theorem Keeps.le_ht (k : φ.Keeps) (b : Bdl (φ Y)) : Bdl Y ∧ ht Y ≤ ht (φ Y) := bdl_and_height_le_of_approximation fun ε e => by
  suffices Bdl Y ∧ ht Y ≤ ht (φ Y) + ε from ⟨Y, this.1, by simpa using e.le, this.2⟩
  by_contra n
  obtain ⟨a, p, h⟩ := ((Filter.eventually_ge_atTop 0).and (eventually_le_ht n)).exists
  have := @k ι _ 0 0 a (-(ht (φ Y) + ε)) Y Y p (fun X x => by rw [← dist_eq_excess_add_excess, deg_zero]; linarith [h X x]) _ b
  simp at this; linarith

def Keeps.ext (k : φ.Keeps) : Ext L L' :=
  { φ with bdl_iff := ⟨fun b => (k.le_ht b).1, fun b => (φ.ht_le b).1⟩, ht_eq := fun b => (φ.ht_le b).2.antisymm (k.le_ht (φ.ht_le b).1).2 }

theorem KeepsSlopes.tilts (k : φ.KeepsSlopes) (π : PrimeDivisors L P) {n : ℕ} (b : Fin n → ℝ) {A : Fin n → L.Sub ι} (a : ∀ j, Bdl (A j))
    (y' : Bdl Y') (y : Bdl Y) (l : Y' ≤ Y) (h : ∀ X, Bdl X → Y' ≤ X → X ≤ Y → deg D X - ∑ j, |b j| * exc X (A j) + w * rk X ≤ m) :
    ∀ X, Bdl X → φ Y' ≤ X → X ≤ φ Y → deg (fun i => φ.div (D i)) X - ∑ j, |b j| * exc X (φ (A j)) + w * rk X ≤ m := by
  induction n generalizing ι m with
  | zero => simpa using k y' y l (by simpa using h)
  | succ n ih =>
    refine fun X x low high => le_of_forall_pos_le_add fun ε e => ?_
    let t (X : L.Sub ι) := ∑ j : Fin n, |b j.succ| * exc X (A j.succ)
    have sub X Z : t (X ⊔ Z) + t (X ⊓ Z) ≤ t X + t Z := by
      simp only [t, ← Finset.sum_add_distrib, ← mul_add]; gcongr 2; exact Super.excess_submodular₃ ..
    let S := (between D y' l).subContinuous t (by (have mathRule0 := @GaussianFoundations.continuous_excess₃.{0,0}; fun_prop)) (fun _ => Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (exc_nonneg ..))
      fun {X Z} x z => by dsimp only [between]; linarith [sub X Z, deg_sup_add_inf D x.1 z.1]
    have d X : S.d X = deg D X - t X := rfl
    obtain ⟨V, p, c, near⟩ := exists_divisor D π.sequence S (fun _ => And.left) (fun X Z _ _ => by simp only [d]; linarith [sub X Z]) (a 0) (b 0) e
    have H : (S.price (A 0) (b 0)).H w ≤ m := Super.H_le _ fun X x => by
      change deg D X - t X - |b 0| * exc X (A 0) + _ ≤ _
      have := h X x.1 x.2.1 x.2.2; rw [Fin.sum_univ_succ] at this; linarith
    have bdl {K : Lin} [World K] {A X : K.Sub ι} (a : Bdl A) (x : Bdl X) : Bdl (lift A X) := by unfold Collect.lift; (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))
    have := ih (D := Sum.elim D (D · + -V)) (m := m + ε + (deg D (A 0) - ddeg V * rk (A 0)) + w * rk (A 0)) (b ·.succ)
      (fun j => bdl (a 0) (a j.succ)) (bdl (a 0) y') (bdl (a 0) y) (lift_mono _ l) (fun Z z l' l => by
        have := near w (Z.map .fst) ⟨Bdl.map z, (map_fst_lift ..).ge.trans (map_mono _ l'), (map_mono _ l).trans (map_fst_lift ..).le⟩
        rw [← lift_map_fst l' l, deg_lift D V (a 0) (Bdl.map z)]
        simp only [excess_lift₂, rk_lift, d, t] at this ⊢; linarith)
      _ (bdl (φ.ht_le (a 0)).1 x) (by simpa using lift_mono _ low) (by simpa using lift_mono _ high)
    rw [show (fun i => φ.div (Sum.elim D (D · + -V) i)) = Sum.elim (fun i => φ.div (D i)) fun i => φ.div (D i) + -φ.div V by simp [funext_iff],
      deg_lift _ _ (φ.ht_le (a 0)).1 x] at this
    have loss := len_le (fun i => φ.div (D i)) (V := φ.div V) (by simpa [p] using φ.div_sup 0 V) (φ (A 0)) X
    simp only [map_lift, excess_lift₂, rk_lift, Fin.sum_univ_succ, φ.divisorDegree_div, φ.rk_eq, deg, φ.vol_eq, c] at this loss ⊢
    linarith [(φ.ht_le (a 0)).2]

theorem KeepsSlopes.keeps (k : φ.KeepsSlopes) (π : PrimeDivisors L P) : φ.Keeps := by
  intro ι _ D w a m R' R p h X x
  have key (A' A : L.Sub ι) : deg (fun i => φ.div (D i)) X + w * rk X ≤ m + a * (exc X (φ A) + exc (φ A') X + exc A R + exc R' A') := by
    revert A; refine le_of_le_on_bundle (c' := by have m := @continuous_excess₃.{0,0}; have pc : Continuous fun A : L.Sub ι => φ A := φ.continuous; fun_prop) fun A b => ?_
    revert A'; refine le_of_le_on_bundle (c' := by have m := @continuous_excess₃.{0,0}; have pc : Continuous fun A : L.Sub ι => φ A := φ.continuous; fun_prop) fun A' b' => ?_
    have := k.tilts π (D := D) (w := w + a) (m := m + a * (rk A' + exc A R + exc R' A')) (fun _ => a) (A := ![A, A']) (by simp [b, b'])
      Bdl.bot Bdl.top bot_le (fun X x _ _ => by
        have := h X x
        grw [excess_triangle₄ X A R, excess_triangle₄ R' A' X, excess_swap₂ X A'] at this
        simp [abs_of_nonneg p]; linarith) X x (by simp) (by simp)
    simp [abs_of_nonneg p, excess_swap₂ X (φ A')] at this ⊢; linarith
  simpa using key R' R

end WeakExt

theorem Ext.keepsSlopes_iff {φ : Ext L L'} : φ.KeepsSlopes ↔
    ∀ ⦃ι : Type⦄ [Finite ι] (D : ι → L.Div) ⦃Y' Y⦄, IsSubbundlePair Y' Y → ∀ w, (hn fun i => φ.div (D i)).h0 (φ Y') (φ Y) w = (hn D).h0 Y' Y w := by
  refine ⟨fun k ι _ D Y' Y h w => le_antisymm (HarderNarasimhanLattice.h0_le _ (φ.isSubbundlePair_map h) fun X x l l' => ?_) (HarderNarasimhanLattice.h0_le _ h fun X x l l' => ?_),
    fun k ι _ D w m Y' Y b' b l h X x low high => ?_⟩
  · have := k (D := D) (w := w) (m := (hn D).h0 Y' Y w + deg D Y' + w * rk Y') h.1 h.2 h.3 (fun X x l l' => by linarith [(hn D).le_h0 h x l l' w]) X x l l'
    rw [φ.deg_eq D h.1, φ.rk_eq]; linarith
  · simpa [φ.deg_eq D h.1, φ.deg_eq D x] using (hn fun i => φ.div (D i)).le_h0 (φ.isSubbundlePair_map h) (φ.bdl_iff.2 x) (φ.mono l) (φ.mono l') w
  · have := (((hn _).le_h0 (φ.isSubbundlePair_map ⟨b', b, l⟩) x low high w).trans_eq (k D ⟨b', b, l⟩ w)).trans
      (show _ ≤ m - deg D Y' - w * rk Y' from HarderNarasimhanLattice.h0_le _ ⟨b', b, l⟩ fun X x l l' => by linarith [h X x l l'])
    rw [φ.deg_eq D b', φ.rk_eq] at this; linarith

theorem Ext.KeepsSlopes.keeps {φ : Ext L L'} (k : φ.KeepsSlopes) (π : PrimeDivisors L P) : φ.Keeps := WeakExt.KeepsSlopes.keeps (φ := φ.weak) k π

end GaussianFoundations
end
end

-- LargeExtensions/Chains.lean
section
noncomputable section
namespace GaussianFoundations.Large
open Lin.Sub Filter Topology Limit
variable {L N : Lin} [World L] [World N] {I ι : Type} [Finite ι] {𝒰 : Ultrafilter I}

theorem eq_of_eventually {u : I → ℝ} {a b} (t : Tendsto u 𝒰 (𝓝 a)) (h : ∀ᶠ i in 𝒰, u i = b) : a = b :=
  tendsto_nhds_unique t (tendsto_nhds_of_eventually_eq h)

theorem divisorDegree_abs_div (φ : Ext L N) (D) : ddeg |φ.div D| = ddeg |D| := by rw [← φ.divisorDegree_div, abs, abs, φ.div_sup, map_neg]

theorem bound_of_ext (φ : Ext L N) {D w a c} {R' R : L.Sub ι} (h : Bound (fun i => φ.div (D i)) w a (φ R') (φ R) c) : Bound D w a R' R c :=
  fun X x => by simpa [φ.deg_eq D x] using h _ (φ.bdl_iff.2 x)

section
variable {K : I → Lin} [∀ i, World (K i)] (Λ : EquivariantLimit 𝒰 K (fun _ => 1) N)

theorem to_lim {X : ∀ i, (K i).Sub ι} {S : Set Site} (c : S.Countable) (o : ∀ᶠ i in 𝒰, On S (X i)) (t : Tame 𝒰 (fun _ => 1) X) :
    Λ.To X (Λ.lim X) := by
  classical
  have e : ∀ᶠ i in 𝒰, (if On S (X i) then X i else ⊥) = X i := o.mono (by simp +contextual)
  obtain ⟨Y, h⟩ := Λ.exists_lim_of_on (X := fun i => if On S (X i) then X i else ⊥) c (fun i => by split <;> simp [*])
    (.of_near fun ε p => ⟨X, t, e.mono fun i e => by simpa [e] using p.le⟩)
  exact (h.congr e).lim_eq ▸ h.congr e

variable [Λ.Diagonal]

theorem bound_lim {D : ι → N.Div} {w a c R' R S' S} (t' : Λ.To R' S') (t : Λ.To R S)
    (h : ∀ᶠ i in 𝒰, Bound (fun j => Λ.term i (D j)) w a (R' i) (R i) c) : Bound D w a S' S c := fun Y b => by
  obtain ⟨X, x⟩ := Λ.exists_best b
  exact le_of_tendsto_of_tendsto ((x.tendsto_deg D).add (x.lim.tendsto_rk.const_mul w))
    ((((x.lim.tendsto_excess₂ t).add (t'.tendsto_excess₂ x.lim)).const_mul a).const_add c) (h.mono fun n h => by simpa using h _ (x.bdl n))

theorem exists_ext_lim {p : I → Prop} (ev : ∀ᶠ i in 𝒰, p i) (χ : ∀ i, p i → Ext L (K i)) (k : ∀ i h, (χ i h).Keeps) :
    ∃ φ : Ext L N, φ.Keeps ∧ (∀ D i h, Λ.term i (φ.div D) = (χ i h).div D) ∧
      ∀ {ι : Type} [Finite ι] {X : L.Sub ι} {Y : ∀ i, (K i).Sub ι}, (∀ i h, χ i h X = Y i) → Λ.To Y (φ X) := by
  classical
  let F {ι : Type} [Finite ι] (X : L.Sub ι) i := if h : p i then χ i h X else ⊥
  have t {ι : Type} [Finite ι] (X : L.Sub ι) : Λ.To (F X) (Λ.lim (F X)) := by
    obtain ⟨S, c, o⟩ := exists_on X
    refine to_lim Λ c (ev.mono fun i h => by simpa [F, h]) fun ε e => ?_
    obtain ⟨Z, b, d⟩ := Degrees.dense.exists_dist_lt X e
    exact ⟨ht Z, ev.mono fun i h => ⟨χ i h Z, (χ i h).bdl_iff.2 b, by simpa [F, h, dist_comm] using d.le, by simp [(χ i h).ht_eq b]⟩⟩
  choose d e using fun D => Λ.exists_div (fun i => if h : p i then (χ i h).div D else 0) (C := ddeg |D|) (ev.mono fun i h => by simp [h, divisorDegree_abs_div])
  let φ : WeakExt L N :=
    { toHom := .mk' (fun X => Λ.lim (F X)) (fun X Y => (((t X).inf (t Y)).congr (ev.mono fun i h => by simp [F, h])).lim_eq)
        (fun f X => (((t X).map f).congr (ev.mono fun i h => by simp [F, h])).lim_eq)
        fun f X => (((t X).comap f).congr (ev.mono fun i h => by simp [F, h])).lim_eq
      rk_eq X := eq_of_eventually (t X).tendsto_rk (ev.mono fun i h => by simp [F, h])
      ht_le b := (t _).ht_le (ev.mono fun i h => by simp [F, h, Ext.bdl_iff, Ext.ht_eq, b])
      div := ⟨⟨d, fun _ _ => Λ.div_ext fun i => by by_cases h : p i <;> simp [e, h]⟩, fun _ _ => Λ.div_ext fun i => by by_cases h : p i <;> simp [e, h]⟩
      div_sup _ _ := Λ.div_ext fun i => by by_cases h : p i <;> simp [e, h, Ext.div_sup]
      divisorDegree_div _ := eq_of_eventually (Λ.tendsto_divisorDegree _) (ev.mono fun i h => by simp [e, h, Ext.divisorDegree_div])
      vol_eq _ X := eq_of_eventually ((t X).tendsto_vol _) (ev.mono fun i h => by simp [F, e, h, Ext.vol_eq])
      map_perm g X := ((Λ.to_perm g (t X)).congr (ev.mono fun i h => by simp [F, h, Ext.map_perm])).lim_eq }
  have keeps : φ.Keeps := fun _ _ _ _ _ _ R' R a b => bound_lim Λ (t R') (t R) (ev.mono fun i h => by simpa [φ, F, e, h] using k i h a b)
  exact ⟨keeps.ext, keeps, fun D i h => (e D i).trans (by simp [h]), fun q => (t _).congr (ev.mono fun i h => by simp [F, h, q])⟩

end

structure Extension (L : Lin) [World L] where
  N : Lin
  [world : World N]
  base : Ext L N
  keeps : base.Keeps
  swaps : (Neutral : Class N).HasSwaps

namespace Extension
instance fgx845_1 : FoundationFieldType (@world) := @world

abbrev self (s : (Neutral : Class L).HasSwaps) : Extension L := ⟨L, .id L, fun _ _ _ _ _ _ _ _ _ h => h, s⟩

abbrev further (m : Extension L) (φ : Ext m.N N) (k : φ.Keeps) (s : (Neutral : Class N).HasSwaps) : Extension L := ⟨N, φ.comp m.base, k.comp m.keeps, s⟩

instance : Preorder (Extension L) where
  le m m' := ∃ φ : Ext m.N m'.N, φ.Keeps ∧ ∀ (ι : Type) [Finite ι] (X : L.Sub ι), φ (m.base X) = m'.base X
  le_refl m := ⟨_, (self m.swaps).keeps, fun _ _ _ => rfl⟩
  le_trans _ _ _ := fun ⟨φ, k, e⟩ ⟨ψ, k', e'⟩ => ⟨ψ.comp φ, k'.comp k, by simp [e, e']⟩

theorem exists_limit (𝒰 : Ultrafilter I) [u : Unbounded (𝒰 : Filter I)] (m : I → Extension L) :
    ∃ (m' : Extension L) (Λ : EquivariantLimit 𝒰 (fun i => (m i).N) (fun _ => 1) m'.N), Λ.Diagonal ∧ (∀ D i, Λ.term i (m'.base.div D) = (m i).base.div D) ∧
      ∀ (ι : Type) [Finite ι] (X : L.Sub ι), Λ.To (fun i => (m i).base X) (m'.base X) := by
  obtain ⟨N, _, ⟨Λ⟩⟩ := EquivariantLimit.exists_equivariantLimit 𝒰 (fun i => (m i).N) fun _ => one_pos
  have : Λ.Diagonal := ⟨u⟩
  obtain ⟨φ, k, d, t⟩ := exists_ext_lim Λ (eventually_true _) (fun i _ => (m i).base) fun i _ => (m i).keeps
  exact ⟨⟨N, φ, k, Λ.hasSwaps_neutral fun i => (m i).swaps⟩, Λ, this, fun D i => d D i trivial, fun _ _ _ => t fun _ _ => rfl⟩

variable [Nonempty (Extension L)]

theorem exists_upper [LinearOrder I] {m : I → Extension L} (h : Monotone m) : ∃ m', ∀ i, m i ≤ m' := by
  cases isEmpty_or_nonempty I; simp
  have : Unbounded (atTop : Filter (I × ℕ)) := ⟨Prod.snd, by rw [← prod_atTop_atTop_eq]; exact tendsto_snd⟩
  obtain ⟨m', Λ, _, -, t⟩ := exists_limit (.of (atTop : Filter (I × ℕ))) (m ·.1)
  refine ⟨m', fun i => ?_⟩
  choose χ k e using fun (j : I × ℕ) (l : (i, 0) ≤ j) => h l.1
  obtain ⟨φ, k, -, t'⟩ := exists_ext_lim Λ ((eventually_ge_atTop (i, 0)).filter_mono (Ultrafilter.of_le _)) χ k
  exact ⟨φ, k, fun ι _ X => (t' fun j l => e j l ι X).unique (t ι X)⟩

theorem exists_forall (P : I → Extension L → Prop) (up : ∀ i, Monotone (P i)) : ∃ m, ∀ i, (∀ m₁, ∃ m₂ ≥ m₁, P i m₂) → P i m := by
  obtain ⟨_, _⟩ := exists_wellFoundedLT I
  let Q i m := (∀ m₁, ∃ m₂ ≥ m₁, P i m₂) → P i m
  obtain ⟨m, e⟩ : ∃ m : I → Extension L, ∀ i, m i = Classical.epsilon fun x => (∀ j < i, m j ≤ x) ∧ Q i x :=
    ⟨_, WellFoundedLT.fix_eq fun i m => Classical.epsilon fun x => (∀ j h, m j h ≤ x) ∧ Q i x⟩
  have h i : (∀ j < i, m j ≤ m i) ∧ Q i (m i) := WellFoundedLT.induction (motive := fun i => (∀ j < i, m j ≤ m i) ∧ Q i (m i)) i fun i h => by
    obtain ⟨x, l⟩ := exists_upper (m := fun j : Set.Iio i => m j) (monotone_iff_forall_lt.2 fun j k => (h k k.2).1 j)
    obtain ⟨y, l', q⟩ : ∃ y ≥ x, Q i y := by
      by_cases d : ∀ m₁, ∃ m₂ ≥ m₁, P i m₂
      exacts [(d x).imp fun _ h => ⟨h.1, fun _ => h.2⟩, ⟨x, le_rfl, d.elim⟩]
    exact e i ▸ Classical.epsilon_spec (p := fun x => (∀ j < i, m j ≤ x) ∧ Q i x) ⟨y, fun j h => (l ⟨j, h⟩).trans l', q⟩
  obtain ⟨x, l⟩ := exists_upper (monotone_iff_forall_lt.2 fun j i => (h i).1 j)
  exact ⟨x, fun i d => up i (l i) ((h i).2 d)⟩

end Extension
end GaussianFoundations.Large
end
end

-- LargeExtensions/Existence/Relations.lean
section
noncomputable section
namespace GaussianFoundations.Large
open Lin.Sub
variable {L : Lin} {ι κ : Type} [Finite ι] [Finite κ]

theorem eq_reindex {e : ι ≃ κ} {X : L.Sub ι} {Y} : Y = X.reindex e ↔ Y.reindex e.symm = X := by
  constructor <;> rintro rfl <;> (apply GaussianFoundations.Lin.Sub.ext; intro) <;> simp

variable [World L]

theorem bound_reindex (e : ι ≃ κ) {D w a c} {R' R : L.Sub ι} :
    Limit.Bound D w a (R'.reindex e) (R.reindex e) c ↔ Limit.Bound (fun i => D (e i)) w a R' R c := by
  refine ⟨fun h X x => by simpa [deg_reindex e D x, excess_reindex] using h _ (Bdl.reindex (e := e) x), fun h X x => ?_⟩
  replace x := Bdl.reindex (e := e.symm) x
  rw [eq_reindex.2 (rfl : X.reindex e.symm = _)]
  simpa only [deg_reindex e D x, excess_reindex, rk_reindex] using h _ x

def Same (D E : L.Div) : Prop := ddeg |D - E| = 0

namespace Same
variable {D D' E E' F F' : L.Div}

@[simp] theorem refl (D : L.Div) : Same D D := by simp [Same]

theorem of_le (h : Same D D') (k : Same E E') (l : ∀ p, |F.1 p - F'.1 p| ≤ |D.1 p - D'.1 p| + |E.1 p - E'.1 p|) : Same F F' :=
  le_antisymm ((divisor_degree_mono (V := |D - D'| + |E - E'|) l).trans (by rw [map_add, h, k, add_zero])) (divisor_degree_nonneg (abs_nonneg _))

theorem symm (h : Same D E) : Same E D := by rwa [Same, abs_sub_comm]
theorem trans (h : Same D E) (k : Same E F) : Same D F := h.of_le k fun _ => abs_sub_le ..
theorem add (h : Same D D') (k : Same E E') : Same (D + E) (D' + E') := h.of_le k fun _ => by simp; grind
theorem sup (h : Same D D') (k : Same E E') : Same (D ⊔ E) (D' ⊔ E') := h.of_le k fun _ => by simp; grind

theorem smul (h : Same D E) (r : ℝ) : Same (r • D) (r • E) := by
  rw [Same, show |r • D - r • E| = |r| • |D - E| by ext; simp [← mul_sub], map_smul, h, smul_zero]

theorem vol_eq {D E : ι → L.Div} (h : ∀ i, Same (D i) (E i)) (X : L.Sub ι) : vol D X = vol E X := by
  have := Fintype.ofFinite ι
  exact sub_eq_zero.1 (abs_nonpos_iff.1 ((abs_vol_sub_vol_le_sum E D X).trans (Finset.sum_eq_zero fun i _ => h i).le))

theorem bound_iff {D E : ι → L.Div} (h : ∀ i, Same (D i) (E i)) {w a c R' R} : Limit.Bound D w a R' R c ↔ Limit.Bound E w a R' R c := by
  simp only [Limit.Bound, deg, vol_eq h]

@[simp] theorem div_iff {N : Lin} [World N] (φ : Ext L N) : Same (φ.div D) (φ.div E) ↔ Same D E := by
  rw [Same, Same, ← φ.divisorDegree_div, abs, abs, φ.div_sup, map_neg, map_sub]

end Same

structure El (m : Extension L) where
  sub (n : ℕ) : m.N.Sub (Fin n)
  div : m.N.Div

variable {m m' : Extension L}

namespace El

instance instNonempty : Nonempty (El m) := ⟨⊥, 0⟩

def get (a : El m) (ι : Type) [Finite ι] : m.N.Sub ι := (a.sub _).reindex (Finite.equivFin ι).symm

def of (X : m.N.Sub ι) : El m := ⟨Function.update ⊥ _ (X.reindex (Finite.equivFin ι)), 0⟩

@[simp] theorem get_of (X : m.N.Sub ι) : (of X).get ι = X := by apply GaussianFoundations.Lin.Sub.ext; intro; simp [get, of]

end El

inductive Symbol (L : Lin) [World L] : ℕ → Type
  | inf (n : ℕ) : Symbol L 3
  | map {n k} (f : Mat (Fin n) (Fin k)) : Symbol L 2
  | comap {n k} (f : Mat (Fin n) (Fin k)) : Symbol L 2
  | perm (n : ℕ) (g : Equiv.Perm Site) : Symbol L 2
  | base {n} (X : L.Sub (Fin n)) : Symbol L 1
  | rk (n : ℕ) (r : ℝ) : Symbol L 1
  | dist (n : ℕ) (r : ℝ) : Symbol L 2
  | ht (n : ℕ) (r : ℝ) : Symbol L 1
  | vol (n : ℕ) (r : ℝ) : Symbol L (n + 1)
  | bound (n : ℕ) (w a c : ℝ) (p : 0 ≤ a) : Symbol L (n + 2)
  | size (r : ℝ) : Symbol L 1
  | div (D : L.Div) : Symbol L 1
  | add (r : ℝ) : Symbol L 3
  | sup : Symbol L 3

def Symbol.Holds {n} (s : Symbol L n) : (Fin n → El m) → Prop := by
  induction s with
  | inf n => exact fun x => (x 0).sub n ⊓ (x 1).sub n = (x 2).sub n
  | map f => exact fun x => ((x 0).sub _).map f = (x 1).sub _
  | comap f => exact fun x => ((x 0).sub _).comap f = (x 1).sub _
  | perm n g => exact fun x => Sited.perm g ((x 0).sub n) = (x 1).sub n
  | base X => exact fun x => (x 0).sub _ = m.base X
  | rk n r => exact fun x => RankLattice.rk ((x 0).sub n) = r
  | dist n r => exact fun x => Dist.dist ((x 0).sub n) ((x 1).sub n) = r
  | ht n r => exact fun x => Bdl ((x 0).sub n) ∧ Degrees.ht ((x 0).sub n) ≤ r
  | vol n r => exact fun x => Degrees.vol (fun i => (x i.succ).div) ((x 0).sub n) = r
  | bound n w a c => exact fun x => Limit.Bound (fun i => (x i.succ.succ).div) w a ((x 0).sub n) ((x 1).sub n) c
  | size r => exact fun x => ddeg |(x 0).div| ≤ r
  | div D => exact fun x => Same (x 0).div (m.base.div D)
  | add r => exact fun x => Same (x 2).div (r • (x 0).div + (x 1).div)
  | sup => exact fun x => Same (x 2).div ((x 0).div ⊔ (x 1).div)

instance : Str (Symbol L) (El m) := ⟨Symbol.Holds⟩

namespace Keeps
variable {t : Set (El m)} {g : El m → El m'} (k : Keeps t g) {a b c : El m} (ha : a ∈ t) (hb : b ∈ t) (hc : c ∈ t)
include k ha

theorem one (r : Symbol L 1) (h : r.Holds fun _ => a) : r.Holds fun _ => g a := k r _ (fun _ => ha) h

theorem rk_eq (ι : Type) [Finite ι] : rk ((g a).get ι) = rk (a.get ι) := by
  simp only [El.get, rk_reindex]; exact k.one ha (.rk _ _) rfl

theorem base {X : L.Sub ι} (h : a.get ι = m.base X) : (g a).get ι = m'.base X := by
  rw [eq_comm, El.get, eq_reindex, ← Lax.map_reindex, eq_comm] at h ⊢; exact k.one ha (.base _) h

theorem ht_le (h : Bdl (a.get ι)) : Bdl ((g a).get ι) ∧ ht ((g a).get ι) ≤ ht (a.get ι) := by
  have b : Bdl (a.sub (Nat.card ι)) := eq_reindex.1 (rfl : a.get ι = _) ▸ Bdl.reindex h
  obtain ⟨b', l⟩ := k.one ha (.ht _ _) ⟨b, le_rfl⟩
  exact ⟨Bdl.reindex b', by rwa [El.get, El.get, ht_reindex _ b, ht_reindex _ b']⟩

theorem vol_eq {d : ι → El m} (h : ∀ i, d i ∈ t) : vol (fun i => (g (d i)).div) ((g a).get ι) = vol (fun i => (d i).div) (a.get ι) := by
  simp only [El.get, vol_reindex]
  exact k (Symbol.vol _ _) (Fin.cons a fun i => d ((Finite.equivFin ι).symm i)) (Fin.cases ha fun _ => h _) rfl

include hb

theorem two (r : Symbol L 2) (h : r.Holds ![a, b]) : r.Holds fun i => g (![a, b] i) := k r _ (by simp [ha, hb]) h

theorem dist_eq (ι : Type) [Finite ι] : dist ((g a).get ι) ((g b).get ι) = dist (a.get ι) (b.get ι) := by
  have e {m : Extension L} (a b : El m) : dist (a.get ι) (b.get ι) = dist (a.sub (Nat.card ι)) (b.sub _) :=
    le_antisymm (dist_comap_le _ (a.sub _) (b.sub _)) <| by
      rw [← eq_reindex.1 (El.get.eq_1 a ι), ← eq_reindex.1 (El.get.eq_1 b ι)]; exact dist_comap_le _ (a.get ι) (b.get ι)
  rw [e, e]; exact k.two ha hb (.dist _ _) rfl

theorem map {f : Mat ι κ} (h : (a.get ι).map f = b.get κ) : ((g a).get ι).map f = (g b).get κ := by
  simp only [El.get, eq_reindex] at h ⊢; simp only [reindex_eq_map, map_map] at h ⊢; exact k.two ha hb (.map _) h

theorem comap {f : Mat ι κ} (h : (a.get κ).comap f = b.get ι) : ((g a).get κ).comap f = (g b).get ι := by
  simp only [El.get, eq_reindex] at h ⊢; simp only [reindex, comap_comap] at h ⊢; exact k.two ha hb (.comap _) h

theorem perm_eq {p} (h : perm p (a.get ι) = b.get ι) : perm p ((g a).get ι) = (g b).get ι := by
  have e {m : Extension L} (a b : El m) : perm p (a.get ι) = b.get ι ↔ perm p (a.sub (Nat.card ι)) = b.sub _ := by
    rw [El.get.eq_1 b, eq_reindex, ← Lax.map_reindex, eq_reindex.1 (rfl : a.get ι = _)]
  exact (e ..).2 (k.two ha hb (.perm _ p) ((e ..).1 h))

theorem bound {d : ι → El m} (h : ∀ i, d i ∈ t) {w p r : ℝ} (l : 0 ≤ p) :
    Limit.Bound (fun i => (d i).div) w p (a.get ι) (b.get ι) r → Limit.Bound (fun i => (g (d i)).div) w p ((g a).get ι) ((g b).get ι) r := by
  simp only [El.get, bound_reindex]
  exact k (Symbol.bound _ w p r l) (Fin.cons a (Fin.cons b fun i => d ((Finite.equivFin ι).symm i))) (Fin.cases ha (Fin.cases hb fun _ => h _))

include hc

theorem three (r : Symbol L 3) (h : r.Holds ![a, b, c]) : r.Holds fun i => g (![a, b, c] i) := k r _ (by simp [Fin.forall_fin_succ, ha, hb, hc]) h

theorem inf (h : a.get ι ⊓ b.get ι = c.get ι) : (g a).get ι ⊓ (g b).get ι = (g c).get ι := by
  have e {m : Extension L} (a b c : El m) : a.get ι ⊓ b.get ι = c.get ι ↔ a.sub (Nat.card ι) ⊓ b.sub _ = c.sub _ := by
    rw [El.get.eq_1 c, eq_reindex]; congr! 1; apply GaussianFoundations.Lin.Sub.ext; intro; simp [El.get]
  exact (e ..).2 (k.three ha hb hc (.inf _) ((e ..).1 h))

omit ha hb hc in
theorem exists_emb (C : Class m.N) (named : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : m.N.Sub ι⦄, C X → ∃ a ∈ t, a.get ι = X) :
    ∃ c : PartialRankEmbedding C m'.N, ∀ (ι : Type) [Finite ι], ∀ a ∈ t, c (a.get ι) = (g a).get ι := by
  have (ι : Type) [Finite ι] (X : m.N.Sub ι) : ∃ Y, ∀ a ∈ t, a.get ι = X → Y = (g a).get ι := by
    by_cases h : ∃ a ∈ t, a.get ι = X
    · obtain ⟨b, hb, rfl⟩ := h
      exact ⟨(g b).get ι, fun a ha e => by simpa [e] using k.dist_eq hb ha ι⟩
    · exact ⟨⊥, fun a ha e => (h ⟨a, ha, e⟩).elim⟩
  choose F e using this
  refine ⟨⟨⟨F _, fun x y => ?_, fun f _ x => ?_, fun f _ x => ?_⟩, fun x => ?_⟩, fun ι _ a h => e ι _ a h rfl⟩ <;> obtain ⟨a, ha, rfl⟩ := named x
  · obtain ⟨b, hb, rfl⟩ := named y
    obtain ⟨c, hc, q⟩ := named (C.inf x y)
    rw [e _ _ a ha rfl, e _ _ b hb rfl, e _ _ c hc q, k.inf ha hb hc q.symm]
  · obtain ⟨c, hc, q⟩ := named (C.map (f := f) x)
    rw [e _ _ a ha rfl, e _ _ c hc q, k.map ha hc q.symm]
  · obtain ⟨c, hc, q⟩ := named (C.comap (f := f) x)
    rw [e _ _ a ha rfl, e _ _ c hc q, k.comap ha hc q.symm]
  · simpa only [e _ _ a ha rfl] using k.rk_eq ha _

end Keeps
end GaussianFoundations.Large
end
end

-- LargeExtensions/Existence/Substructure.lean
section
noncomputable section
namespace GaussianFoundations.Large
open Lin.Sub
variable {L K N : Lin} {ι κ : Type} [Finite ι] [Finite κ]

structure PartialClassEmbedding (N : Lin) [World N] where
  dom : Class N
  emb : PartialRankEmbedding dom N
  ht_le {ι : Type} [Finite ι] {Y : N.Sub ι} : dom Y → Bdl Y → Bdl (emb Y) ∧ ht (emb Y) ≤ ht Y
  on {ι : Type} [Finite ι] {Y : N.Sub ι} {S} : dom Y → On S Y → On S (emb Y)

structure Part [World K] [World N] (χ : Ext K N) where
  P : Class N
  closed : P.Closed
  perm_mem {ι : Type} [Finite ι] (g) {X : N.Sub ι} : P X → P (perm g X)
  Q : Submodule ℝ K.Div
  sup_mem {D E} : D ∈ Q → E ∈ Q → D ⊔ E ∈ Q
  copy {ι κ : Type} [Finite ι] [Finite κ] {X X' : N.Sub ι} {D : ι → K.Div} (Y : N.Sub κ) : P X → P X' → (∀ i, D i ∈ Q) →
    ∃ c : PartialClassEmbedding N, (c.dom X ∧ c.emb X = X) ∧ (c.dom X' ∧ c.emb X' = X') ∧ c.dom Y ∧ P (c.emb Y) ∧
      ∀ Z, c.dom Z → vol (fun i => χ.div (D i)) (c.emb Z) = vol (fun i => χ.div (D i)) Z

theorem isPacking_iff [Ranked L] [Ranked N] {P : Class L} (φ : PartialRankEmbedding P N) {Φ : L.Sub (ι ⊕ Unit)} (d : P Φ) [Nonempty ι] :
    IsPacking (φ Φ) ↔ IsPacking Φ := by
  have e {L : Lin} (Φ : L.Sub (ι ⊕ Unit)) : IsPacking Φ ↔ Φ.map .fst = ((Φ.map .fst).comap (.pull fun _ => ())).pow ι ∧
      Φ.map .snd = ⊤ ∧ Φ ⊓ ker .fst = ⊥ ∧ Φ ⊓ ker .snd = ⊥ :=
    ⟨fun ⟨⟨Q, h⟩, a, b, c⟩ => ⟨by rw [h]; apply GaussianFoundations.Lin.Sub.ext; intro; simp, a, b, c⟩, fun ⟨h, a, b, c⟩ => ⟨⟨_, h⟩, a, b, c⟩⟩
  rw [e, e]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ ?_)) <;> rw [← φ.eq_iff (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))))] <;> simp (disch := (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) [-PartialRankEmbedding.eq_iff]

theorem carries_iff [Ranked L] [Ranked N] {P : Class L} (φ : PartialRankEmbedding P N) {G} {X Y : L.Sub ι} (d : P G) (x : P X) (y : P Y) :
    Limit.Carries (φ G) (φ X) (φ Y) ↔ Limit.Carries G X Y := by
  have e {L : Lin} G (X Y : L.Sub ι) : Limit.Carries G X Y ↔ G.map .fst = ⊤ ∧ G.map .snd = ⊤ ∧ G ⊓ ker .fst = ⊥ ∧ G ⊓ ker .snd = ⊥ ∧
      Limit.each ι G ⊓ X.comap .fst = Limit.each ι G ⊓ Y.comap .snd :=
    ⟨fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩, fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩⟩
  simp only [e, Limit.each]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))) <;> rw [← φ.eq_iff (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))))] <;>
    simp (disch := (intros; (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))))) [-PartialRankEmbedding.eq_iff]

namespace Part
variable [World K] [World N] {χ : Ext K N} (A : Part χ)

def lin : Lin := A.P.lin

instance : Tensor A.lin := A.P.linTensor A.perm_mem
instance : Complete A.lin := A.P.complete_lin A.closed

def up : Emb A.lin N := A.P.emb

theorem up_mem (X : A.lin.Sub ι) : A.P (A.up X) := A.P.incl_mem X
theorem exists_up {X : N.Sub ι} (h : A.P X) : ∃ Y, A.up Y = X := ⟨A.P.toLin X h, rfl⟩
@[simp] theorem up_perm (g) (X : A.lin.Sub ι) : A.up (perm g X) = perm g (A.up X) := rfl
theorem on_up {S} {X : A.lin.Sub ι} : On S (A.up X) ↔ On S X := A.P.on_incl A.perm_mem

def divisors : Divisors where
  P := (Degrees.divisors K).P
  group := A.Q.map (Submodule.subtype _)
  sup_mem := by rintro _ _ ⟨D, d, rfl⟩ ⟨E, e, rfl⟩; exact ⟨_, A.sup_mem d e, rfl⟩
  degree := ddeg ∘ₗ Submodule.inclusion (Submodule.map_subtype_le ..)
  degree_nonneg _ h := (Degrees.divisors K).degree_nonneg _ h

def incl : A.divisors.group →ₗ[ℝ] K.Div := Submodule.inclusion (Submodule.map_subtype_le ..)
def div : A.divisors.group →ₗ[ℝ] N.Div := χ.div ∘ₗ A.incl

theorem div_mem (D) : A.incl D ∈ A.Q := by obtain ⟨_, D, h, rfl⟩ := D; exact h

omit [Finite ι] [Finite κ] in
theorem div_elim (D : ι → _) (E : κ → _) : (fun i => A.div (Sum.elim D E i)) = Sum.elim (fun i => A.div (D i)) fun k => A.div (E k) :=
  Sum.comp_elim ..

instance : Degrees A.lin where
  divisors := A.divisors
  Bdl := Bdl.preimage A.up.toHom
  ht X := ht (A.up X)
  vol D X := vol (fun i => A.div (D i)) (A.up X)
  dense := Metric.dense_iff.2 fun X ε p => by
    obtain ⟨Y, b, l⟩ := Degrees.dense.exists_dist_lt (A.up X) p
    obtain ⟨c, x, -, y, m, -⟩ := A.copy Y (A.up_mem X) (A.up_mem X) fun _ => zero_mem _
    obtain ⟨Z, e⟩ := A.exists_up m
    exact ⟨Z, by rwa [Metric.mem_ball', ← A.up.dist_eq, e, ← x.2, c.emb.dist_eq x.1 y], show Bdl (A.up Z) from e ▸ (c.ht_le y b).1⟩
  closed c := (Degrees.closed c).preimage A.up.continuous
  ht_nonneg h := ht_nonneg h
  ht_top := by simp
  ht_prod h h' := by simpa using ht_prod h h'
  continuous_vol _ := (continuous_vol _).comp A.up.continuous
  vol_zero _ := by simp
  vol_bot _ := by simpa using Degrees.vol_bot _
  vol_add D E X := by simp only [map_add, Degrees.vol_add]; congr 2; exact χ.divisorDegree_div _
  vol_prod D E X Y := by rw [div_elim, Lax.map_prod, vol_prod]
  vol_diagonal D E := by rw [div_elim, Hom.map_comap, Lax.map_bot]; exact (Degrees.vol_diagonal ..).trans (χ.div_inf .. ▸ χ.divisorDegree_div (A.incl D ⊓ A.incl E))
  exact {_ _ _ _ f D E X} i h := by
    simpa using Degrees.exact (L := N) (D := fun i => A.div (D i)) (E := fun i => A.div (E i)) (fun k x z => i k x fun j l => z j (χ.div_mono l)) h

instance : Invariant A.lin := ⟨fun g X => Invariant.bdl_perm (X := A.up X) g, fun g X => ht_perm (X := A.up X) g, fun g _ X => vol_perm g _ (A.up X)⟩

theorem deg_eq (D : ι → A.lin.Div) (X : A.lin.Sub ι) : deg D X = deg (fun i => A.div (D i)) (A.up X) := rfl

def ext' : Ext A.lin N := ⟨A.up, .rfl, fun _ => rfl, A.div, fun D E => χ.div_sup (A.incl D) (A.incl E), fun _ => χ.divisorDegree_div _, fun _ _ => rfl, fun _ _ => rfl⟩

theorem keeps : A.ext'.Keeps := fun ι _ D w a m R' R _ h Y b => by
  obtain ⟨c, x', x, y, m, v⟩ := A.copy Y (A.up_mem R') (A.up_mem R) fun i => A.div_mem (D i)
  obtain ⟨Z, e⟩ := A.exists_up m
  have := h Z (show Bdl (A.up Z) from e ▸ (c.ht_le y b).1)
  rw [deg_eq, ← A.up.rk_eq, ← A.up.excess_hom_eq, ← A.up.excess_hom_eq, e, ← x.2, ← x'.2, c.emb.rk_eq y, c.emb.exc_apply_apply y x.1, c.emb.exc_apply_apply x'.1 y] at this
  exact (add_le_add (sub_le_sub (v Y y).ge (c.ht_le y b).2) le_rfl).trans this

theorem slopesLe_up {D : ι → A.lin.Div} {X' X : A.lin.Sub ι} {a} (b' : Bdl X') (b : Bdl X) (l : X' ≤ X) (h : SlopesLe D X' X a) :
    SlopesLe (fun i => A.div (D i)) (A.up X') (A.up X) a := fun Y y k k' => by
  have : deg (fun i => A.div (D i)) Y + -a * rk Y ≤ deg D X' - a * rk X' :=
    Ext.Keeps.slopes (φ := A.ext') A.keeps (D := D) (Y' := X') (Y := X) b' b l (fun Z z k k' => by linarith [h Z z k k']) Y y k k'
  rw [← deg_eq, A.up.rk_eq]; linarith

theorem neutral_of_copy {c : PartialClassEmbedding N} {Y : N.Sub ι} {Z} (e : A.up Z = c.emb Y) (d : c.dom Y) (n : Neutral Y) : Neutral Z :=
  show Neutral (A.up Z) from e ▸ neutral_iff_le.2 (n.2 ▸ c.ht_le d n.1)

theorem up_tens (X : A.lin.Sub ι) (Y : A.lin.Sub κ) : A.up (X.tens Y) = (A.up X).tens (A.up Y) := by simp [tens]

instance : World A.lin where
  exists_packing ι _ _ := by
    obtain ⟨Φ, p, n⟩ := World.exists_packing (L := N) ι
    obtain ⟨c, -, -, d, m, -⟩ := A.copy (ι := ι) Φ A.P.top A.P.top fun _ => zero_mem _
    obtain ⟨Z, e⟩ := A.exists_up m
    exact ⟨Z, (isPacking_iff (A.up.toPartialRankEmbedding ⊤) trivial).1 (by rwa [Emb.toPEmb_apply, e, isPacking_iff _ d]), A.neutral_of_copy e d n⟩
  deg_tens D E _ X Y x y b b' := by
    simp only [deg_eq, up_tens, map_add]; exact World.deg_tens (fun i => A.div (D i)) (fun i => A.div (E i)) (A.on_up.2 x) (A.on_up.2 y) b b'
  slopes_tens D E _ X' X Y' Y x' x y' y b' b c' c l l' := by
    obtain ⟨e, s⟩ := World.slopes_tens (fun i => A.div (D i)) (fun i => A.div (E i)) (A.on_up.2 x') (A.on_up.2 x) (A.on_up.2 y') (A.on_up.2 y) b' b c' c l l'
    simp only [← up_tens, ← Hom.map_sup] at e s
    exact ⟨by simpa only [deg_eq, map_add] using e, fun _ _ h k Z z low high => by
      simpa only [deg_eq, map_add, Emb.rk_eq] using s _ _ (A.slopesLe_up b' b l h) (A.slopesLe_up c' c l' k) (A.up Z) z low high⟩

theorem hasSwaps (s : (Neutral : Class N).HasSwaps) : (Neutral : Class A.lin).HasSwaps := fun g R r f ι _ X ε p => by
  obtain ⟨θ, G, Y, n, o, h, h', l⟩ := s g R r f (A.up X) ε p
  obtain ⟨c, x, x', d, m, -⟩ := A.copy (G.prod Y) (A.up_mem X) (A.up_mem (perm g X)) fun _ => zero_mem _
  have key {κ : Type} [Finite κ] f (Z : N.Sub κ) (e : (G.prod Y).comap f = Z) : c.dom Z ∧ ∃ Z', A.up Z' = c.emb Z :=
    e ▸ ⟨c.dom.comap d, A.exists_up (c.emb.map_comap f d ▸ A.P.comap m)⟩
  obtain ⟨d, G', e⟩ := key .inl G (by apply GaussianFoundations.Lin.Sub.ext; intro; simp)
  obtain ⟨y, Y', e'⟩ := key .inr Y (by apply GaussianFoundations.Lin.Sub.ext; intro; simp)
  have : Limit.Carries (A.up G') (A.up X) (A.up Y') := by rw [e, e', ← x.2, carries_iff _ d x.1 y]; exact Limit.carries_iff.2 ⟨θ, h, h'⟩
  obtain ⟨θ, h, h'⟩ := Limit.carries_iff.1 ((carries_iff (A.up.toPartialRankEmbedding ⊤) trivial trivial trivial).1 this)
  exact ⟨θ, G', Y', A.neutral_of_copy e d n, A.on_up.1 (e ▸ c.on d o), h, h',
    by rwa [← A.up.dist_eq, e', ← x'.2, c.emb.dist_eq y x'.1]⟩

theorem exists_ext [World L] (A : Part (.id N)) (φ : Ext L N) (k : φ.Keeps) (p : ∀ (ι : Type) [Finite ι] (X : L.Sub ι), A.P (φ X)) (q : ∀ D, φ.div D ∈ A.Q) :
    ∃ ψ : Ext L A.lin, ψ.Keeps ∧ (∀ (ι : Type) [Finite ι] (X : L.Sub ι), A.up (ψ X) = φ X) ∧ ∀ D, A.div (ψ.div D) = φ.div D := by
  let F {ι : Type} [Finite ι] (X : L.Sub ι) : A.lin.Sub ι := A.P.toLin _ (p ι X)
  exact ⟨⟨⟨.mk' F (fun X Y => A.up.eq_iff.1 (φ.map_inf X Y)) (fun f X => A.up.eq_iff.1 (φ.map_map f X))
    fun f X => A.up.eq_iff.1 (φ.map_comap f X), φ.rk_eq⟩, φ.bdl_iff, φ.ht_eq, (Submodule.subtype _ ∘ₗ φ.div).codRestrict _ fun D => ⟨_, q D, rfl⟩,
    fun D E => Subtype.ext (congrArg Subtype.val (φ.div_sup D E) :), φ.divisorDegree_div, φ.vol_eq, fun g X => A.up.eq_iff.1 (φ.map_perm g X)⟩,
    fun _ _ _ _ _ _ _ _ a h => bound_of_ext A.ext' (k a h), fun _ _ _ => rfl, fun _ => rfl⟩

end Part
end GaussianFoundations.Large
end
end

-- LargeExtensions/Existence/RichSets.lean
section
noncomputable section
namespace GaussianFoundations.Large.Rich
open Lin.Sub Set Filter Topology
variable {L : Lin} [World L] {ι κ : Type} [Finite ι] [Finite κ] {m m' : Extension L} {t : Set (El m)} (r : Rich t) {a b : El m}
include r

theorem two (ha : a ∈ t) (hb : b ∈ t) (c : El m) :
    ∃ (s : Set (El m)) (g : El m → El m), Keeps s g ∧ a ∈ s ∧ b ∈ s ∧ c ∈ s ∧ g c ∈ t ∧ g a = a ∧ g b = b :=
  let ⟨g, k, h, e⟩ := r {a, b, c} (by simp)
  ⟨_, g, k, by simp [*]⟩

theorem one (c : El m) : ∃ g : El m → El m, Keeps {c} g ∧ g c ∈ t := (r {c} (by simp)).imp fun _ h => ⟨h.1, h.2.1 c⟩

theorem base (X : L.Sub ι) : ∃ a ∈ t, a.get ι = m.base X := let ⟨_, k, h⟩ := r.one (.of (m.base X)); ⟨_, h, k.base rfl (by simp)⟩

def cls : Class m.N where
  Mem {ι} _ X := ∃ a ∈ t, a.get ι = X
  top {ι} _ := by simpa using r.base (ι := ι) ⊤
  inf := by
    rintro ι _ _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    obtain ⟨s, g, k, ha, hb, hc, h, e⟩ := r.two ha hb (.of (a.get ι ⊓ b.get ι))
    exact ⟨_, h, by simpa only [e] using (k.inf ha hb hc (El.get_of _).symm).symm⟩
  map := by
    rintro ι κ _ _ f _ ⟨a, ha, rfl⟩
    obtain ⟨s, g, k, ha, -, hc, h, e⟩ := r.two ha ha (.of ((a.get ι).map f))
    exact ⟨_, h, by simpa only [e] using (k.map ha hc (El.get_of _).symm).symm⟩
  comap := by
    rintro ι κ _ _ f _ ⟨a, ha, rfl⟩
    obtain ⟨s, g, k, ha, -, hc, h, e⟩ := r.two ha ha (.of ((a.get κ).comap f))
    exact ⟨_, h, by simpa only [e] using (k.comap ha hc (El.get_of _).symm).symm⟩

theorem cls_get (ha : a ∈ t) : r.cls (a.get ι) := ⟨a, ha, rfl⟩

theorem cls_sub (ha : a ∈ t) (n : ℕ) : r.cls (a.sub n) := by
  have := r.cls.reindex (e := (Finite.equivFin (Fin n)).symm.symm) (r.cls_get ha)
  rwa [eq_reindex.1 (rfl : a.get _ = _), Nat.card_fin] at this

theorem cls_perm (p) {X : m.N.Sub ι} : r.cls X → r.cls (perm p X) := by
  rintro ⟨a, ha, rfl⟩
  obtain ⟨s, g, k, ha, -, hc, h, e⟩ := r.two ha ha (.of (perm p (a.get ι)))
  exact ⟨_, h, by simpa only [e] using (k.perm_eq ha hc (El.get_of _).symm).symm⟩

theorem closed : r.cls.Closed := fun ι _ => IsSeqClosed.isClosed fun X Y h l => by
  choose a ha e using h
  obtain ⟨g, k, h, f⟩ := r (insert (.of Y) (range a)) ((countable_range a).insert _)
  refine ⟨_, h (.of Y), tendsto_nhds_unique (tendsto_iff_dist_tendsto_zero.2 ((tendsto_iff_dist_tendsto_zero.1 l).congr fun n => ?_)) l⟩
  simpa [f, ha, e] using (k.dist_eq (a := a n) (b := .of Y) (by simp) (by simp) ι).symm

theorem exists_bdl_sub_dist_le (ha : a ∈ t) (n : ℕ) {ε : ℝ} (p : 0 < ε) : ∃ b ∈ t, Bdl (b.sub n) ∧ dist (b.sub n) (a.sub n) ≤ ε := by
  obtain ⟨Z, b, d⟩ := Degrees.dense.exists_dist_lt (a.sub n) p
  obtain ⟨c, rfl⟩ : ∃ c : El m, c.sub n = Z := ⟨⟨Function.update ⊥ n Z, 0⟩, by simp⟩
  obtain ⟨s, g, k, ha, -, hc, h, e, -⟩ := r.two ha ha c
  have : dist ((g a).sub n) ((g c).sub n) = dist (a.sub n) (c.sub n) := k.two ha hc (.dist n _) rfl
  exact ⟨_, h, (k.one hc (.ht n _) ⟨b, le_rfl⟩).1, by rw [dist_comm, ← e, this]; exact d.le⟩

theorem div (D : L.Div) : ∃ a ∈ t, Same a.div (m.base.div D) :=
  let ⟨_, k, h⟩ := r.one ⟨⊥, m.base.div D⟩; ⟨_, h, k.one rfl (.div D) (Same.refl _)⟩

theorem add (ha : a ∈ t) (hb : b ∈ t) (x : ℝ) : ∃ c ∈ t, Same c.div (x • a.div + b.div) :=
  let ⟨_, _, k, ha, hb, hc, h, e⟩ := r.two ha hb ⟨⊥, x • a.div + b.div⟩
  ⟨_, h, by simpa [Symbol.Holds, e] using k.three ha hb hc (.add x) (Same.refl _)⟩

def representedDivisors : Submodule ℝ m.N.Div :=
  { carrier := {D | ∃ a ∈ t, Same a.div D}
    zero_mem' := by simpa using r.div 0, add_mem' := fun ⟨_, ha, s⟩ ⟨_, hb, s'⟩ => let ⟨c, h, e⟩ := r.add ha hb 1; ⟨c, h, e.trans (by simpa using s.add s')⟩
    smul_mem' x _ := fun ⟨_, ha, s⟩ =>
      let ⟨_, hb, s'⟩ := r.div 0; let ⟨c, h, e⟩ := r.add ha hb x; ⟨c, h, e.trans (by simpa using (s.smul x).add s')⟩ }

theorem sup (ha : a ∈ t) (hb : b ∈ t) : ∃ c ∈ t, Same c.div (a.div ⊔ b.div) :=
  let ⟨_, _, k, ha, hb, hc, h, e⟩ := r.two ha hb ⟨⊥, a.div ⊔ b.div⟩
  ⟨_, h, by simpa [Symbol.Holds, e] using k.three ha hb hc .sup (Same.refl _)⟩

theorem sup_mem {D E} : D ∈ r.representedDivisors → E ∈ r.representedDivisors → D ⊔ E ∈ r.representedDivisors := fun ⟨_, ha, s⟩ ⟨_, hb, s'⟩ =>
  (r.sup ha hb).imp fun _ h => ⟨h.1, h.2.trans (s.sup s')⟩

def part {K : Lin} [World K] (χ : Ext K m.N) (Q : Submodule ℝ K.Div) (sup : ∀ {D E}, D ∈ Q → E ∈ Q → D ⊔ E ∈ Q) (named : ∀ D ∈ Q, χ.div D ∈ r.representedDivisors) :
    Part χ := by
  refine ⟨r.cls, r.closed, r.cls_perm, Q, sup, ?_⟩
  rintro ι κ _ _ _ _ D Y ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ q
  choose d hd same using fun i => named _ (q i)
  let C := ((Class.gen fun _ : Unit => a.get ι).adjoin fun _ : Unit => b.get ι).adjoin fun _ : Unit => Y
  have : Countable C.Members := (((Class.isCountable_gen _).adjoin _).adjoin _).members
  let s := insert a (insert b (range d)) ∪ range fun Z : C.Members => (⟨Function.update ⊥ Z.1 Z.2.1, 0⟩ : El m)
  have mem ⦃ι : Type⦄ [Finite ι] ⦃Z : m.N.Sub ι⦄ (z : C Z) : ∃ c ∈ s, c.get ι = Z := ⟨.of Z, .inr ⟨⟨_, _, C.reindex z⟩, rfl⟩, El.get_of Z⟩
  obtain ⟨g, k, h, fix⟩ := r s ((((countable_range d).insert b).insert a).union (countable_range _))
  obtain ⟨c, e⟩ := k.exists_emb C mem
  have y : C Y := Class.adjoin_self _ (fun _ : Unit => Y) ()
  refine ⟨⟨C, c, fun z => ?_, fun z ⟨T, l, n, o⟩ => ⟨T, l, n, fun p f => ?_⟩⟩,
    ⟨Class.le_adjoin _ _ (Class.le_adjoin _ _ (Class.gen_self (fun _ : Unit => a.get ι) ())), by simp [e, fix, s, ha]⟩,
    ⟨Class.le_adjoin _ _ (Class.adjoin_self _ (fun _ : Unit => b.get ι) ()), by simp [e, fix, s, hb]⟩, y, ?_, fun Z z => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := mem z; rw [e _ x hx]; exact k.ht_le hx
  · obtain ⟨x, hx, rfl⟩ := mem z; rw [e _ x hx, k.perm_eq hx hx (o p f)]
  · obtain ⟨x, hx, q⟩ := mem y; exact ⟨_, h x, by rw [← e _ x hx, q]⟩
  · obtain ⟨x, hx, rfl⟩ := mem z
    simpa [e _ x hx, fix, s, hd, Same.vol_eq same] using k.vol_eq hx (d := d) (by simp [s])

theorem exists_embedding_of_preserves_relations {g : El m → El m'} (k : Keeps t g) (φ : Ext m'.N m.N) : ∃ (P : Lin) (_ : World P) (i : Ext P m.N) (j : Ext P m'.N),
    (Neutral : Class P).HasSwaps ∧ i.Keeps ∧ j.Keeps ∧ ∀ a ∈ t, (∀ (ι : Type) [Finite ι], ∃ Z, i Z = a.get ι ∧ j Z = (g a).get ι) ∧
      ∀ V, Same a.div (φ.div V) → Same (g a).div V → ∃ U, i.div U = φ.div V ∧ j.div U = V := by
  let Q V := ∃ a ∈ t, Same a.div (φ.div V) ∧ Same (g a).div V
  have zero : Q 0 := let ⟨a, h, s⟩ := r.div 0; ⟨a, h, by simpa using s, by simpa [Symbol.Holds] using k.one h (.div 0) s⟩
  have add (x : ℝ) {U V} : Q U → Q V → Q (x • U + V) := fun ⟨a, ha, s, u⟩ ⟨b, hb, s', v⟩ =>
    let ⟨c, hc, e⟩ := r.add ha hb x
    ⟨c, hc, e.trans (by simpa using (s.smul x).add s'), Same.trans (k.three ha hb hc (.add x) e) ((u.smul x).add v)⟩
  have sup {U V} : Q U → Q V → Q (U ⊔ V) := fun ⟨a, ha, s, u⟩ ⟨b, hb, s', v⟩ =>
    let ⟨c, hc, e⟩ := r.sup ha hb
    ⟨c, hc, e.trans (φ.div_sup U V ▸ s.sup s'), Same.trans (k.three ha hb hc .sup e) (u.sup v)⟩
  let S : Submodule ℝ m'.N.Div := ⟨⟨⟨{V | Q V}, fun u v => by simpa using add 1 u v⟩, zero⟩, fun x _ u => by simpa using add x u zero⟩
  let A := r.part φ S sup fun V (h : Q V) => h.imp fun _ h => ⟨h.1, h.2.1⟩
  obtain ⟨c, e⟩ := k.exists_emb r.cls fun _ _ _ => id
  let F := c.compEmb A.up fun _ _ => A.up_mem
  have name {ι : Type} [Finite ι] (Z : A.lin.Sub ι) : ∃ a ∈ t, A.ext' Z = a.get ι ∧ F Z = (g a).get ι := by
    obtain ⟨a, h, q⟩ := A.up_mem Z; exact ⟨a, h, q.symm, (congrArg (c ·) q.symm).trans (e ι a h)⟩
  choose d hd s s' using fun D : A.lin.Div => show ∃ a ∈ t, Same a.div (A.ext'.div D) ∧ Same (g a).div (A.incl D) from A.div_mem D
  let j : WeakExt A.lin m'.N := ⟨F, fun {_ _ Z} b => by
    obtain ⟨a, h, p, q⟩ := name Z
    rw [← A.ext'.ht_eq b, p, q]; exact k.ht_le h (p ▸ b), A.incl, fun _ _ => rfl, fun _ => rfl, fun D Z => by
    obtain ⟨a, h, p, q⟩ := name Z
    rw [← A.ext'.vol_eq, p, q, ← Same.vol_eq fun i => s (D i), ← k.vol_eq h fun i => hd (D i)]; exact (Same.vol_eq (fun i => s' (D i)) _).symm, fun π Z => by
    obtain ⟨a, h, p, q⟩ := name Z; obtain ⟨b, h', p', q'⟩ := name (perm π Z)
    rw [q, q', k.perm_eq h h' (by rw [← p, ← p', Ext.map_perm])]⟩
  have keeps : j.Keeps := fun ι _ D w x y R' R l b => by
    obtain ⟨a', h', p', (q' : j _ = _)⟩ := name R'; obtain ⟨a, h, p, (q : j _ = _)⟩ := name R
    rw [q, q']
    exact (Same.bound_iff fun i => s' (D i)).1 (k.bound h' h (fun i => hd (D i)) l ((Same.bound_iff fun i => s (D i)).2 (p ▸ p' ▸ A.keeps l b)))
  exact ⟨_, _, A.ext', keeps.ext, A.hasSwaps m.swaps, A.keeps, keeps, fun a h => ⟨fun ι _ => ⟨r.cls.toLin _ (r.cls_get h), rfl, e ι a h⟩,
    fun V s s' => ⟨⟨_, V, ⟨a, h, s, s'⟩, rfl⟩, rfl, rfl⟩⟩⟩

end GaussianFoundations.Large.Rich
end
end

-- LargeExtensions/Existence/Limits.lean
section
noncomputable section
namespace GaussianFoundations.Large
open Lin.Sub Filter Topology
variable {L : Lin} [World L] {I : Type} {𝒰 : Ultrafilter I} {m : I → Extension L} {m' : Extension L}
  (Λ : EquivariantLimit 𝒰 (fun i => (m i).N) (fun _ => 1) m'.N)

def limDiv (D : ∀ i, (m i).N.Div) : m'.N.Div := Classical.epsilon fun E => ∀ i, Λ.term i E = D i

theorem term_limDiv {D : ∀ i, (m i).N.Div} {C} (h : ∀ᶠ i in 𝒰, ddeg |D i| ≤ C) : ∀ i, Λ.term i (limDiv Λ D) = D i :=
  Classical.epsilon_spec (Λ.exists_div D (C := C) (by simpa using h))

theorem same_of_eventually {D E} (h : ∀ᶠ i in 𝒰, Same (Λ.term i D) (Λ.term i E)) : Same D E :=
  eq_of_eventually (Λ.tendsto_divisorDegree _) (by simpa [Same] using h)

theorem keeps_lim [Λ.Diagonal] (term_base : ∀ D i, Λ.term i (m'.base.div D) = (m i).base.div D)
    (to_base : ∀ (ι : Type) [Finite ι] (X : L.Sub ι), Λ.To (fun i => (m i).base X) (m'.base X))
    {m₀ : Extension L} {t : Set (El m₀)} {g : ∀ i, El m₀ → El (m i)} (r : Rich t) (k : ∀ᶠ i in 𝒰, Keeps t (g i)) :
    Keeps t fun a => (⟨fun n => Λ.lim fun i => (g i a).sub n, limDiv Λ fun i => (g i a).div⟩ : El m') := by
  intro _ q x hx h
  have T j n : Λ.To (fun i => (g i (x j)).sub n) (Λ.lim fun i => (g i (x j)).sub n) := by
    obtain ⟨S, c, o⟩ := Sited.exists_fixed ((x j).sub n)
    refine to_lim Λ c (k.mono fun i k => (on_iff c).2 fun p h => k.two (hx j) (hx j) (.perm n p) (o p h)) fun ε p => ?_
    obtain ⟨b, hb, z, d⟩ := r.exists_bdl_sub_dist_le (hx j) n p
    refine ⟨ht (b.sub n), k.mono fun i k => ?_⟩
    obtain ⟨z, l⟩ := k.one hb (.ht n _) ⟨z, le_rfl⟩
    exact ⟨_, z, Eq.trans_le (k.two hb (hx j) (.dist n _) rfl) d, by simpa using l⟩
  have D j := term_limDiv Λ (D := fun i => (g i (x j)).div) (k.mono fun i k => k.one (hx j) (.size (ddeg |(x j).div|)) le_rfl)
  replace h := k.mono fun i k => k q x hx h
  cases q with
  | inf n => exact (((T 0 n).inf (T 1 n)).congr h).unique (T 2 n)
  | map f => exact (((T 0 _).map f).congr h).unique (T 1 _)
  | comap f => exact (((T 0 _).comap f).congr h).unique (T 1 _)
  | perm n p => exact ((Λ.to_perm p (T 0 n)).congr h).unique (T 1 n)
  | base X => exact ((T 0 _).congr h).unique (to_base _ X)
  | rk n r => exact eq_of_eventually (T 0 n).tendsto_rk h
  | dist n r => exact eq_of_eventually ((T 0 n).tendsto_dist (T 1 n)) h
  | ht n r => exact (T 0 n).ht_le (by simp only [div_one]; exact h)
  | vol n r => exact eq_of_eventually ((T 0 n).tendsto_vol _) (by simp only [div_one, D]; exact h)
  | bound n => exact bound_lim Λ (T 0 n) (T 1 n) (by simp only [D]; exact h)
  | size r => exact le_of_tendsto (Λ.tendsto_divisorDegree _) (by simp only [div_one, Limit.term_abs, D]; exact h)
  | div E => exact same_of_eventually Λ (by simp only [D, term_base]; exact h)
  | add r => exact same_of_eventually Λ (by simp only [map_add, map_smul, D]; exact h)
  | sup => exact same_of_eventually Λ (by simp only [Λ.term_sup, D]; exact h)

theorem exists_generic_above (s : (Neutral : Class L).HasSwaps) : ∃ (m : Extension L) (A : Set (El m)), Generic A := by
  have : Nonempty (Extension L) := ⟨.self s⟩
  refine Generic.exists _ fun I 𝒰 _ m => ?_
  obtain ⟨m', Λ, _, d, t⟩ := Extension.exists_limit 𝒰 m
  exact ⟨m', fun x => ⟨fun n => Λ.lim fun i => (x i).sub n, limDiv Λ fun i => (x i).div⟩, fun _ _ _ => keeps_lim Λ d t⟩

end GaussianFoundations.Large
end
end

-- LargeExtensions/Existence/Main.lean
section
noncomputable section
namespace GaussianFoundations.Large
open Lin.Sub Set
variable {L : Lin} [World L] {m m' : Extension L}

def El.map (φ : Ext m.N m'.N) (a : El m) : El m' := ⟨fun n => φ (a.sub n), φ.div a.div⟩

theorem El.get_map (φ : Ext m.N m'.N) (a : El m) (ι : Type) [Finite ι] : (a.map φ).get ι = φ (a.get ι) := (φ.map_reindex ..).symm

theorem holds_ext (φ : Ext m.N m'.N) (k : φ.Keeps) (p : ∀ (ι : Type) [Finite ι] (X : L.Sub ι), φ (m.base X) = m'.base X)
    (q : ∀ D, φ.div (m.base.div D) = m'.base.div D) {n} (r : Symbol L n) (x : Fin n → El m) : r.Holds (fun i => (x i).map φ) ↔ r.Holds x := by
  cases r with
  | ht n r => exact (and_congr_left' φ.bdl_iff).trans (and_congr_right fun b => by simp only [El.map, φ.ht_eq b])
  | bound n w a c l => exact ⟨bound_of_ext φ, k l⟩
  | _ => simp only [Symbol.Holds, El.map, ← φ.map_inf, ← φ.map_map, ← φ.map_comap, ← φ.map_perm, ← p, ← q, φ.eq_iff, φ.rk_eq, φ.dist_eq,
      φ.vol_eq, divisorDegree_abs_div, ← φ.div.map_smul, ← φ.div.map_add, ← φ.div_sup, Same.div_iff]

theorem exists_large {P : Type} [Infinite P] (π : PrimeDivisors L P) (s : (Neutral : Class L).HasSwaps) :
    ∃ (L' : Lin) (_ : World L') (φ : Ext L L'), φ.Keeps ∧ Integers.Large L' := by
  obtain ⟨m, A, h⟩ := exists_generic_above s
  let B := h.rich.part (.id _) h.rich.representedDivisors h.rich.sup_mem fun _ => id
  obtain ⟨ψ, keeps, p, q⟩ := B.exists_ext m.base m.keeps (fun _ _ => h.rich.base) h.rich.div
  let m₀ : Extension L := ⟨_, ψ, keeps, B.hasSwaps m.swaps⟩
  refine ⟨_, _, ψ, keeps, m₀.swaps, fun φ k s σ _ X V Y => ?_⟩
  replace k := k.keeps (ψ.weak.primes π)
  let m' := m₀.further φ k s
  have (a) (ha : a ∈ A) : ∃ b : El m₀, b.map B.ext' = a :=
    ⟨⟨fun n => h.rich.cls.toLin _ (h.rich.cls_sub ha n), _, _, ⟨a, ha, .refl _⟩, rfl⟩, rfl⟩
  choose! down up using this
  have low : Keeps A down := fun _ r x hx H =>
    (holds_ext (m := m₀) B.ext' B.keeps p q r fun i => down (x i)).1 (by simp only [up _ (hx _)]; exact H)
  let f (a : El m) : El m' := (down a).map φ
  choose a ha e using fun n => B.up_mem (X n)
  choose d hd same using fun n => B.div_mem (V n)
  have fa n : (f (a n)).get (σ n) = φ (X n) := (El.get_map (m := m₀) (m' := m') φ _ (σ n)).trans <| φ.eq_iff.2 <| B.ext'.eq_iff.1 <|
    (El.get_map (m := m₀) (m' := m) B.ext' _ (σ n)).symm.trans ((congrArg (El.get · (σ n)) (up _ (ha n))).trans (e n))
  have fd n : Same (f (d n)).div (φ.div (V n)) := (Same.div_iff φ).2 <| (Same.div_iff B.ext').1 <| by
    have := same n; rw [← up _ (hd n)] at this; exact this
  obtain ⟨t, g, l, r, k', mem, back⟩ := h m' f (fun _ r x hx H => (holds_ext (m := m₀) (m' := m') φ k (fun _ _ _ => rfl) (fun _ => rfl) r _).2 (low r x hx H)) _
    (((countable_range fun n => f (a n)).union (countable_range fun n => f (d n))).union (countable_range fun n => El.of (m := m') (Y n)))
  simp only [union_subset_iff, range_subset_iff] at l
  obtain ⟨P, _, i, j, s, ki, kj, H⟩ := r.exists_embedding_of_preserves_relations (m' := m₀) (g := fun b => down (g b)) (fun _ r x hx H => low r _ (fun _ => mem _) (k' r x hx H)) φ
  refine ⟨P, _, i, j, s, ki.slopes, kj.slopes, fun n => ⟨((H _ (l.2 n)).1 (σ n)).imp fun _ h => h.1.trans (El.get_of _),
    ((H _ (l.1.1 n)).1 (σ n)).imp fun _ h => ⟨h.1.trans (fa n), h.2.trans (φ.eq_iff.1 ?_)⟩, (H _ (l.1.2 n)).2 _ (fd n) ((Same.div_iff φ).1 ?_)⟩⟩
  · have := fd n; rw [← back _ (l.1.2 n) ⟨_, hd n, rfl⟩] at this; exact this
  · exact (El.get_map (m := m₀) (m' := m') φ _ (σ n)).symm.trans ((congrArg (El.get · (σ n)) (back _ (l.1.1 n) ⟨_, ha n, rfl⟩)).trans (fa n))

end GaussianFoundations.Large
end
end

-- Motives/GaloisCurves/DivisorCopies.lean
section
noncomputable section
namespace GaussianFoundations.Motives.GaloisCurveConstruction
open Lin.Sub Set GaussianFoundations.Large

structure Twisted (L : Lin) [World L] where
  ι : Type
  [finite : Finite ι]
  X : L.Sub ι
  D : ι → Option L.Div

instance fgx1117_1 : FoundationFieldType (@Twisted.finite) := @Twisted.finite

def CopiesDivisors (L : Lin) [World L] : Prop := ∀ {L' : Lin} [World L'] (φ : Ext L L'), φ.Keeps → (Neutral : Class L').HasSwaps →
  ∀ (U : L'.Div) {α : Type} [Countable α] (T : α → Twisted L), ∃ V, ∀ n,
    vol (fun i => ((T n).D i).elim V id) (T n).X = vol (fun i => ((T n).D i).elim U φ.div) (φ (T n).X)

theorem exists_large {L : Lin} [World L] {P : Type} [Infinite P] (π : PrimeDivisors L P) (s : (Neutral : Class L).HasSwaps) :
    ∃ (L' : Lin) (_ : World L') (φ : Ext L L'), φ.Keeps ∧ Integers.Large L' ∧ CopiesDivisors L' := by
  obtain ⟨m, A, h⟩ := exists_generic_above s
  let B := h.rich.part (.id _) h.rich.representedDivisors h.rich.sup_mem fun _ => id
  obtain ⟨ψ, keeps, p, q⟩ := B.exists_ext m.base m.keeps (fun _ _ => h.rich.base) h.rich.div
  let m₀ : Extension L := ⟨_, ψ, keeps, B.hasSwaps m.swaps⟩
  have (a) (ha : a ∈ A) : ∃ b : El m₀, b.map B.ext' = a :=
    ⟨⟨fun n => h.rich.cls.toLin _ (h.rich.cls_sub ha n), _, _, ⟨a, ha, .refl _⟩, rfl⟩, rfl⟩
  choose! down up using this
  have low : Keeps A down := fun _ r x hx H =>
    (holds_ext (m := m₀) B.ext' B.keeps p q r fun i => down (x i)).1 (by simp only [up _ (hx _)]; exact H)
  have sub {ι : Type} [Finite ι] (X : m₀.N.Sub ι) : ∃ a ∈ A, (down a).get ι = X := (B.up_mem X).imp fun a ⟨ha, e⟩ =>
    ⟨ha, B.ext'.eq_iff.1 <| (El.get_map (m := m₀) (m' := m) B.ext' _ ι).symm.trans ((congrArg (El.get · ι) (up _ ha)).trans e)⟩
  have div (V : m₀.N.Div) : ∃ a ∈ A, Same (down a).div V := (B.div_mem V).imp fun a ⟨ha, e⟩ =>
    ⟨ha, (Same.div_iff B.ext').1 (by rw [← up _ ha] at e; exact e)⟩
  choose d hd same using div
  refine ⟨_, _, ψ, keeps, ⟨m₀.swaps, fun φ k s σ _ X V Y => ?_⟩, fun φ k s U α _ T => ?_⟩
  on_goal 1 => replace k := k.keeps (ψ.weak.primes π)
  all_goals
    let m' := m₀.further φ k s
    let f (a : El m) : El m' := (down a).map φ
    have high : Keeps A f := fun _ r x hx H => (holds_ext (m := m₀) (m' := m') φ k (fun _ _ _ => rfl) (fun _ => rfl) r _).2 (low r x hx H)
    have fd V : Same (f (d V)).div (φ.div V) := (Same.div_iff φ).2 (same V)
    have get a (ι : Type) [Finite ι] : (f a).get ι = φ ((down a).get ι) := El.get_map (m := m₀) (m' := m') φ _ ι
  · choose a ha e using fun n => sub (X n)
    have fa n : (f (a n)).get (σ n) = φ (X n) := (get ..).trans (congrArg (φ ·) (e n))
    obtain ⟨t, g, l, r, k', mem, back⟩ := h m' f high _
      (((countable_range fun n => f (a n)).union (countable_range fun n => f (d (V n)))).union (countable_range fun n => El.of (m := m') (Y n)))
    simp only [union_subset_iff, range_subset_iff] at l
    obtain ⟨P, _, i, j, s, ki, kj, H⟩ := r.exists_embedding_of_preserves_relations (m' := m₀) (g := fun b => down (g b)) (fun _ r x hx H => low r _ (fun _ => mem _) (k' r x hx H)) φ
    refine ⟨P, _, i, j, s, ki.slopes, kj.slopes, fun n => ⟨((H _ (l.2 n)).1 (σ n)).imp fun _ h => h.1.trans (El.get_of _),
      ((H _ (l.1.1 n)).1 (σ n)).imp fun _ h => ⟨h.1.trans (fa n), h.2.trans (φ.eq_iff.1 ?_)⟩, (H _ (l.1.2 n)).2 _ (fd _) ((Same.div_iff φ).1 ?_)⟩⟩
    · have := fd (V n); rw [← back _ (l.1.2 n) ⟨_, hd _, rfl⟩] at this; exact this
    · exact (get ..).symm.trans ((congrArg (El.get · (σ n)) (back _ (l.1.1 n) ⟨_, ha n, rfl⟩)).trans (fa n))
  · choose a ha e using fun n => sub (T n).X
    let b (x : Σ n, (T n).ι) : El m' := ((T x.1).D x.2).elim ⟨⊥, U⟩ fun V => f (d V)
    obtain ⟨t, g, l, -, k', mem, back⟩ := h m' f high _ ((countable_range fun n => f (a n)).union (countable_range b))
    simp only [union_subset_iff, range_subset_iff] at l
    have K : Keeps t fun x => f (g x) := fun _ r x hx H => high r _ (fun _ => mem _) (k' r x hx H)
    refine ⟨(down (g ⟨⊥, U⟩)).div, fun n => ?_⟩
    have := K.vol_eq (l.1 n) (d := fun i => b ⟨n, i⟩) fun _ => l.2 _
    rw [back _ (l.1 n) ⟨_, ha n, rfl⟩, get, e] at this
    refine (φ.vol_eq ..).symm.trans (((Same.vol_eq (fun i => ?_) _).symm.trans this).trans (Same.vol_eq (fun i => ?_) _))
    · have := l.2 ⟨n, i⟩
      dsimp only [b] at this ⊢
      generalize (T n).D i = V at this
      cases V
      exacts [.refl _, (congrArg (Same ·.div _) (back _ this ⟨_, hd _, rfl⟩)).mpr (fd _)]
    · dsimp only [b]
      cases (T n).D i
      exacts [.refl _, fd _]

end GaussianFoundations.Motives.GaloisCurveConstruction
end
end

-- Integers/ThetaCode.lean
section
noncomputable section
namespace GaussianFoundations
open Lin.Sub Filter Topology Galois MeasureTheory
variable {L L' : Lin} [World L] [World L'] {ι : Type} [Finite ι]

namespace Integers

def Theta.map (Θ : Theta L) (φ : WeakExt L L') : Theta L' where
  primes := φ.primes Θ.primes
  A t := φ (Θ.A t)
  uniformContinuous := φ.isometry.uniformContinuous.comp Θ.uniformContinuous
  ht_le := Θ.ht_le.imp fun _ h t => (φ.ht_le (h t).1).imp_right (·.trans (h t).2)
  congruent := by simpa only [WeakExt.primes, ← map_smul, φ.distAt_eq] using Θ.congruent
  exists_ne := by simpa using Θ.exists_ne

variable [PrimeNumbers] (Θ : Theta L)

abbrev ratPrimes : Primes .line where
  P := Nat.Primes
  cls p := Flow.line.real (Real.log p)
  pos_pos := log_prime_pos
  tendsto_pos := tendsto_log_prime
  equidistributed f c s := by
    let e : Flow.line ≃ₜ ℝ := .refl _
    convert (PrimeNumbers.out (f ∘ e.symm) (c.comp e.symm.continuous) (s.comp_homeomorph _)).comp (tendsto_comap (f := Flow.line.pos)) using 2
    · simp only [Flow.exp_real, Real.exp_log (prime_pos _)]; rfl
    · exact Flow.line.measurePreserving_pos.integral_comp e.measurableEmbedding (f ∘ e.symm)

namespace Theta

def code : Code L ratPrimes where
  toPrimeDivisors := Θ.primes
  A z := Θ.A (Flow.line.pos z)
  bdl _ := (Θ.ht_le.choose_spec _).1
  uniformContinuous := Θ.uniformContinuous
  ht_le := Θ.ht_le.imp fun _ h _ => (h _).2
  congruent ε e := by
    obtain ⟨C, k⟩ := Θ.congruent
    obtain ⟨h, p, l⟩ := exists_pos_mul_lt e C
    exact ⟨h, p, (k h p).mono fun q k z => by simpa [Flow.exp] using (k (Flow.line.pos z) 1 le_rfl).trans l.le⟩
  exists_ne := Θ.exists_ne

theorem lipschitz : Θ.code.Lipschitz :=
  Θ.congruent.imp fun _ k h p => (k h p).mono fun q k z j l => by simpa [Flow.exp, code] using k (Flow.line.pos z) j l

theorem faithful : Θ.code.Faithful := fun _ h _ => h

theorem mem_symmetries (u) : u ∈ symmetries Θ.code.A := Integers.mem_symmetries fun _ g z _ n => Θ.code.rk_translate g z n u

def cover : Cover Θ .line :=
  have h := exists_acts Θ.code.uniformContinuous.continuous (.id _) Θ.mem_symmetries
  ⟨⟨Θ.field, h.choose, le_rfl, h.choose_spec⟩, fun _ h _ => h, fun h _ => h⟩

end Theta
end Integers
end GaussianFoundations
end
end

-- Integers/ExtensionPlaces.lean
section
noncomputable section
namespace GaussianFoundations.Integers
open Lin.Sub Filter Topology Galois Places MeasureTheory Set BoundedContinuousFunction
variable {L L' : Lin} [World L] [Sheaves L] [Places L] [World L'] [Sheaves L'] [Places L'] (φ : WeakExt L L') (D : PrimeDivisors L Nat.Primes)
  (p : Nat.Primes) {ι α : Type} [Finite ι] {Z : Flow}

theorem integral_dist_ext (X Y : L.Sub ι) :
    ∫ v, dist (val v (φ X)) (val v (φ Y)) ∂placesOver (φ.primes D) p = ∫ v, dist (val v X) (val v Y) ∂placesOver D p := by
  simp only [integral_placesOver]
  refine tendsto_nhds_unique (tendsto_distAt ((φ.primes D).div_nonneg p) _ _) ?_
  simpa only [WeakExt.primes, ← map_smul, φ.distAt_eq, φ.divisorDegree_div] using tendsto_distAt (D.div_nonneg p) X Y

private theorem rk_inf_eq {β : Type*} [Lattice β] [OrderBot β] [RankLattice β] (a b : β) : rk (a ⊓ b) = (rk a + rk b - dist a b) / 2 := by
  rw [dist_eq_rk]; linarith [rk_sup_add_inf a b]

private def meets (X Y : α → L.Sub ι) (v : L.Place) (a : α) : Icc (0 : ℝ) (Nat.card ι) := ⟨rk (val v (X a) ⊓ val v (Y a)), rk_nonneg _, rk_le_card _⟩

private theorem measurable_meets (X Y : α → L.Sub ι) : Measurable (meets X Y) :=
  measurable_pi_iff.2 fun a => Measurable.subtype_mk (Continuous.measurable (by simp only [rk_inf_eq, Spec.rk_eq]; have cd := continuous_dist_val (X a) (Y a); fun_prop))

theorem joint_law [Countable α] (X Y : α → L.Sub ι) {s : Set (α → ℝ)} (m : MeasurableSet s) :
    placesOver (φ.primes D) p {v | (fun a => dist (val v (φ (X a))) (val v (φ (Y a)))) ∈ s} =
      placesOver D p {v | (fun a => dist (val v (X a)) (val v (Y a))) ∈ s} := by
  let x (a : α) : (α → Icc (0 : ℝ) (Nat.card ι)) →ᵇ ℝ := mkOfCompact ⟨fun f => f a, by fun_prop⟩
  have key : (placesOver (φ.primes D) p).map (meets (fun a => φ (X a)) fun a => φ (Y a)) = (placesOver D p).map (meets X Y) := by
    refine ext_of_forall_mem_subalgebra_integral_eq_of_polish (A := ⟨Algebra.adjoin ℝ (range x), fun h => h⟩) (fun f g ne => ?_) fun f h => ?_
    · obtain ⟨a, ne⟩ := Function.ne_iff.1 ne
      exact ⟨_, ⟨_, ⟨x a, Algebra.subset_adjoin ⟨a, rfl⟩, rfl⟩, rfl⟩, Subtype.val_injective.ne ne⟩
    replace h : f ∈ Submodule.span ℝ (Submonoid.closure (range x)) := (Algebra.adjoin_eq_span ℝ _).le h
    induction h using Submodule.span_induction with
    | zero => simp
    | add f g _ _ a b => simp [integral_add (f.integrable _) (g.integrable _), a, b]
    | smul c f _ a => simp [integral_const_mul, a]
    | mem f h =>
      obtain ⟨κ, _, A, B, e, e'⟩ : ∃ (κ : Type) (_ : Finite κ) (A B : L.Sub κ), (∀ v, f (meets X Y v) = rk (val v A ⊓ val v B)) ∧
          ∀ v, f (meets (fun a => φ (X a)) (fun a => φ (Y a)) v) = rk (val v (φ A) ⊓ val v (φ B)) := by
        induction h using Submonoid.closure_induction with
        | mem f h => obtain ⟨a, rfl⟩ := h; exact ⟨ι, ‹_›, X a, Y a, fun _ => rfl, fun _ => rfl⟩
        | one => exact ⟨Unit, inferInstance, ⊤, ⊤, by simp⟩
        | mul f g _ _ a b =>
          obtain ⟨κ, _, A, B, e, e'⟩ := a
          obtain ⟨μ, _, A', B', k, k'⟩ := b
          obtain ⟨S, c, a, b, a', b'⟩ := Site.exists_large ((eventually_on A).and ((eventually_on B).and ((eventually_on A').and (eventually_on B'))))
          obtain ⟨π, d⟩ := Site.exists_disjoint c c
          have mul {L : Lin} [World L] [Sheaves L] [Places L] (v : L.Place) {A B : L.Sub κ} {A' B' : L.Sub μ} (a : On S A) (b : On S B) (a' : On S A')
              (b' : On S B') : rk (val v A ⊓ val v B) * rk (val v A' ⊓ val v B') = rk (val v (A.tens (perm π A')) ⊓ val v (B.tens (perm π B'))) := by
            replace a' := On.compl (On.image a' π) d
            replace b' := On.compl (On.image b' π) d
            rw [val_tens v ⟨S, a, a'⟩, val_tens v ⟨S, b, b'⟩, tens_inf_tens, Tensor.rk_tens ((On S).inf (on_val v a) (on_val v b))
              ((On _).inf (on_val v a') (on_val v b')), val_perm, val_perm, ← Hom.map_inf, Emb.rk_eq]
          let j : SitedFieldEmbedding L L' := ⟨φ.toEmb, φ.map_perm⟩
          refine ⟨_, inferInstance, A.tens (perm π A'), B.tens (perm π B'), fun v => ?_, fun v => ?_⟩
          · rw [← mul v a b a' b', ← e, ← k]; rfl
          · simp only [tens, Hom.map_inf, Lax.map_left, Lax.map_right, φ.map_perm]
            exact (congrArg₂ _ (e' v) (k' v)).trans (mul v (j.on a) (j.on b) (j.on a') (j.on b'))
      simp [integral_map (measurable_meets ..).aemeasurable f.continuous.aestronglyMeasurable, e, e', rk_inf_eq, integral_div,
        integral_sub (integrable_const _) (integrable_dist_val ..), integral_dist_ext]
  have := congrArg (· ((fun f a => rk (X a) + rk (Y a) - 2 * (f a).1) ⁻¹' s)) key
  have t : MeasurableSet ((fun (f : α → Icc (0 : ℝ) (Nat.card ι)) a => rk (X a) + rk (Y a) - 2 * (f a).1) ⁻¹' s) := m.preimage (by fun_prop)
  simp only [Measure.map_apply (measurable_meets ..) t] at this
  simpa [preimage, meets, rk_inf_eq, mul_div_cancel₀] using this

variable {S : Set Z} {B : Z → L.Sub ι}

theorem placesOver_exists_ext (s : IsCompact S) (c : Continuous B) (Y : L.Sub ι) :
    placesOver (φ.primes D) p {v | ¬∃ u ∈ S, val v (φ (B u)) = val v (φ Y)} = placesOver D p {v | ¬∃ u ∈ S, val v (B u) = val v Y} := by
  obtain ⟨T, sub, count, d⟩ := s.isSeparable.exists_countable_dense_subset
  have := count.to_subtype
  have e {β : Type} [MetricSpace β] {f : Z → β} (c : Continuous f) y : (∀ n : ℕ, ∃ a : T, dist (f a) y < 1 / (n + 1)) ↔ ∃ u ∈ S, f u = y := by
    have : closure (f '' T) = f '' S := (closure_minimal (image_mono sub) (s.image c).isClosed).antisymm ((image_mono d).trans (image_closure_subset_closure_image c))
    rw [← mem_image, ← this, image_eq_range, Metric.mem_closure_range_iff_nat]; simp only [dist_comm]
  convert joint_law φ D p (fun a : T => B a) (fun _ => Y) (s := {f | ¬∀ n : ℕ, ∃ a, f a < 1 / (n + 1)}) (measurableSet_setOfPred.2 (by fun_prop)) using 4
  · exact (e ((val _).continuous.comp (φ.continuous.comp c)) _).symm.not
  · exact (e ((val _).continuous.comp c) _).symm.not

theorem placesOver_iUnion_le {I : Type*} [Nonempty I] {U : I → Set L.Place} (o : ∀ i, IsOpen (U i)) (d : Directed (· ⊆ ·) U) {ε}
    (h : ∀ i, placesOver D p (U i) ≤ ε) : placesOver D p (⋃ i, U i) ≤ ε := by
  obtain ⟨T, sub, c, ae⟩ := (placesOver D p).exists_ae_subset_biUnion_countable (C := range U) (forall_mem_range.2 fun i => (o i).measurableSet)
  have m : MeasurableSet (⋃₀ T) := (isOpen_sUnion fun _ k => (sub k).elim fun i e => e ▸ o i).measurableSet
  have e {P : L.Place → Prop} : (∀ᵐ v ∂placesOver D p, P v) ↔ ∀ᵐ v, 0 < order (D.div p) v → P v :=
    (ae_withDensity_iff (measurable_order _).ennreal_ofReal).trans (by simp)
  have k := ae_forall_of_isClosed (P := fun i v => v ∉ U i) (m.compl.inter (measurableSet_lt (measurable_const (a := (0 : ℝ))) (measurable_order (D.div p))))
    (fun i => (o i).isClosed_compl) fun i => (e.1 (ae _ ⟨i, rfl⟩)).mono fun v h s m => s.1 (h s.2 m)
  refine (measure_mono_ae (t := ⋃₀ T) (e.2 (k.mono fun v h l m => by_contra fun n => (mem_iUnion.1 m).elim (h ⟨n, l⟩)))).trans ?_
  have := c.to_subtype
  choose f hf using fun t : T => sub t.2
  rw [sUnion_eq_iUnion, iUnion_eq_iUnion_finset, Monotone.measure_iUnion (s := fun s : Finset T => ⋃ i ∈ s, i.1) fun _ _ l => biUnion_subset_biUnion_left l]
  refine iSup_le fun s => ?_
  classical
  obtain ⟨i, l⟩ := d.finset_le (s.image f)
  exact (measure_mono (iUnion₂_subset fun t m => hf t ▸ l _ (Finset.mem_image_of_mem f m))).trans (h i)

theorem isClosed_exists_val (s : IsCompact S) (c : Continuous B) (Y : L.Sub ι) : IsClosed {v : L.Place | ∃ u ∈ S, val v (B u) = val v Y} := by
  have := isCompact_iff_compactSpace.1 s
  have k : Continuous fun x : L.Sub ι × L.Place => dist (val x.2 x.1) (val x.2 Y) :=
    continuous_prod_of_continuous_lipschitzWith _ 1 (fun X => continuous_dist_val X Y) fun v => .mk_one fun X X' =>
      (dist_dist_dist_le_left ..).trans ((val v).dist_le X X')
  convert isClosedMap_snd_of_compactSpace (X := S) _ (isClosed_eq (k.comp ((c.comp continuous_subtype_val).prodMap continuous_id)) (continuous_const (y := 0))) using 1
  ext; simp; exact bex_def.symm

theorem Acts.placesOver_periods_le {F : SubField L} (ρ : Acts Z F) (s : IsCompact S) : placesOver D p {v | ¬∃ u ∈ S, u ∈ ρ.periods v} ≤
    placesOver (φ.primes D) p {v | ¬∃ u ∈ S, ∀ (ι : Type) [Finite ι] (B : L.Sub ι), F B → val v (φ (ρ u B)) = val v (φ B)} := by
  let I := Σ' (ι : Type) (_ : Finite ι) (B : L.Sub ι), F B
  let P (v : L.Place) : I → Set Z := fun ⟨_, _, B, _⟩ => {u | val v (ρ u B) = val v B}
  have : Nonempty I := ⟨Unit, inferInstance, ⊤, by simp⟩
  have dir (i j : I) : ∃ k, ∀ v, P v k ⊆ P v i ∩ P v j := by
    obtain ⟨ι, _, B, b⟩ := i
    obtain ⟨κ, _, C, c⟩ := j
    refine ⟨⟨_, inferInstance, _, F.prod b c⟩, fun v u (h : _ = _) => ?_⟩
    rw [← dist_eq_zero, PHom.map_prod _ b c, Lax.map_prod, Lax.map_prod, dist_prod, add_eq_zero_iff_of_nonneg dist_nonneg dist_nonneg] at h
    exact h.imp dist_eq_zero.1 dist_eq_zero.1
  refine (measure_mono fun v h => ?_).trans (placesOver_iUnion_le D p (U := fun i => {v | ¬∃ u ∈ S, u ∈ P v i})
    (fun ⟨_, _, B, b⟩ => (isClosed_exists_val s (ρ.continuous b) B).isOpen_compl)
    (fun i j => (dir i j).imp fun k h => ⟨fun v => mt (.imp fun _ => .imp_right fun m => (h v m).1), fun v => mt (.imp fun _ => .imp_right fun m => (h v m).2)⟩)
    fun ⟨ι, _, B, b⟩ => (placesOver_exists_ext φ D p s (ρ.continuous b) B).ge.trans (measure_mono fun v => mt (.imp fun _ => .imp_right fun h => h ι B b)))
  by_contra n
  have c : ∀ i, IsClosed (P v i) := fun ⟨_, _, B, b⟩ => isClosed_eq ((val v).continuous.comp (ρ.continuous b)) continuous_const
  obtain ⟨i, e⟩ := s.elim_directed_family_closed (P v) c (by
    rw [Set.disjoint_left]; exact fun u m k => h ⟨u, m, fun ι _ B b => mem_iInter.1 k ⟨ι, ‹_›, B, b⟩⟩) fun i j => (dir i j).imp fun k h => subset_inter_iff.1 (h v)
  exact n (mem_iUnion.2 ⟨i, fun ⟨u, m, k⟩ => Set.disjoint_left.1 e m k⟩)

end GaussianFoundations.Integers
end
end

-- Motives/NumberFields/Statement.lean
section
namespace GaussianFoundations.Motives
open Filter Topology Integers

def TrueFrobenius {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} (N : Cover Θ (.prod GalQ)) : Prop :=
  ∀ U ∈ 𝓝 (1 : GalQ), ∀ᶠ x in likely Θ.primes, ∃ σ, IsFrobenius x.1 σ ∧
    ∀ u ∈ N.act.periods x.2, (Flow.prod GalQ).pos u = Real.log x.1 → σ⁻¹ * Flow.snd GalQ u ∈ U

class NumberFields : Prop where
  out : ∃ (L₀ : Lin) (_ : World L₀) (Θ : Integers.Theta L₀), (Neutral : Class L₀).HasSwaps ∧
    ∀ (L : Lin) [World L] [Sheaves L] [Places L] [Integers.Large L] (φ : Ext L₀ L),
      HasReadings L ∧ ∃ N : Cover (Θ.map φ.weak) (.prod GalQ), TrueFrobenius N

end GaussianFoundations.Motives
end

-- Integers/CoverAsCurve.lean
section
noncomputable section
namespace GaussianFoundations
open Lin.Sub Filter Topology Galois Places MeasureTheory

namespace Integers
variable {L : Lin} [World L] {Θ : Theta L} {Z : Flow} {ι : Type} [Finite ι] {X : L.Sub ι}

structure Realisation (N : Cover Θ Z) (L' : Lin) [World L'] [Sheaves L'] [Places L'] where
  ext : Ext L L'
  keeps : ext.Keeps
  swaps : (Neutral : Class L').HasSwaps
  curve : Curve L' Z
  const {ι : Type} [Finite ι] {X : L.Sub ι} : Neutral X → curve.C (ext X)
  alg {ι : Type} [Finite ι] {X : L.Sub ι} : N.field X → curve.Alg (ext X)
  code : ∃ A, N.field A ∧ ∀ z, curve.A z = ext (N.act z A)
  off (t) : On curve.σ.sitesᶜ (ext (Θ.A t))
  rich : ∃ b : Probe.Bounds .line, b.Lipschitz ∧ Probe.Rich b curve.C.toClass fun t => ext (Θ.A (Flow.line.pos t))
  generic (D : Class L') (G : Set (Equiv.Perm Site)) : D ≤ curve.C.toClass → D.IsCountable → G.Countable →
    ∃ Y, IsGeneric curve.C (fun t : Flow.line => ext (Θ.A (Flow.line.pos t))) D G Y ∧
      volume {v : L'.Place | ∃ s, ∀ t, val v (ext (Θ.A (Flow.line.pos t))) = val v (Y (t * s))} ≠ 0

class CoversAreCurves : Prop where
  fixed {L : Lin} [World L] [HasCopies L] (Θ : Theta L) : ∃ (L' : Lin) (_ : World L') (_ : Sheaves L') (_ : Places L') (φ : Ext L L'),
    ∀ {Z : Flow} (N : Cover Θ Z), ∃ R : Realisation N L', R.ext = φ

theorem CoversAreCurves.out [CoversAreCurves] [HasCopies L] (N : Cover Θ Z) :
    ∃ (L' : Lin) (_ : World L') (_ : Sheaves L') (_ : Places L'), Nonempty (Realisation N L') :=
  let ⟨L', _, _, _, _, h⟩ := fixed Θ; ⟨L', _, _, _, (h N).nonempty⟩

class ThetaIsCurve : Prop where
  out {L : Lin} [World L] (Θ : Theta L) : (Neutral : Class L).HasSwaps →
    ∃ (L' : Lin) (_ : World L') (_ : Sheaves L') (_ : Places L') (φ : Ext L L') (c : Curve L' .line), φ.Keeps ∧ (Neutral : Class L').HasSwaps ∧
      (∀ t, c.A t = φ (Θ.A (Flow.line.pos t))) ∧ ∀ (ι : Type) [Finite ι] (X : L.Sub ι), Neutral X → c.C (φ X)

namespace Realisation
variable {N : Cover Θ Z} {L' : Lin} [World L'] [Sheaves L'] [Places L'] (R : Realisation N L')

def field : SubField L' := ⟨R.curve.Alg, R.curve.closed_alg, fun _ _ => R.curve.alg_perm.2⟩

theorem alg_le_above : R.curve.Alg ≤ R.ext.above N.field.toClass := by
  obtain ⟨A, m, e⟩ := R.code
  exact R.curve.alg_le (R.ext.closed_above N.field.closed) (fun _ _ _ h => R.ext.neutral_le_above N.act.constants_le (R.curve.C.neutral h))
    fun g z => by rw [e, ← R.ext.map_perm]; exact R.ext.above_self (N.field.perm_mem g (N.act.mem z m))

theorem eventually_tr {Y : L'.Sub ι} (h : R.curve.Alg Y) (u) : ∀ᶠ c : Copy L' L in R.ext.copies, c (R.curve.tr u Y) = N.act u (c Y) := by
  have good {ι : Type} [Finite ι] {Y : L'.Sub ι} (h : R.curve.Alg Y) :
      ∀ᶠ c : Copy L' L in R.ext.copies, c.dom Y ∧ c.dom (R.curve.tr u Y) ∧ N.field (c Y) :=
    (R.ext.eventually_dom _).and ((R.ext.eventually_dom _).and (R.alg_le_above h))
  obtain ⟨A, m, e⟩ := R.code
  obtain ⟨X, x, l⟩ := Class.closure_iff_seq.1 h
  have key n : ∀ᶠ c : Copy L' L in R.ext.copies, c (R.curve.tr u (X n)) = N.act u (c (X n)) := by
    refine Class.adjoin_induction (p := fun Y => ∀ᶠ c : Copy L' L in R.ext.copies, c (R.curve.tr u Y) = N.act u (c Y)) (x n)
      (fun X k => ?_) (fun p => ?_) (fun X Y a b h k => ?_) (fun f X a h => ?_) fun f X a h => ?_
    · filter_upwards [R.ext.eventually_dom X] with c d using by simp [k, c.neutral d (R.curve.C.neutral k)]
    · rw [Curve.tr_perm, Curve.tr_code, e, e, ← R.ext.map_perm, ← R.ext.map_perm]
      filter_upwards [R.ext.eventually_fix (perm p.1 (N.act (p.2 * u) A)), R.ext.eventually_fix (perm p.1 (N.act p.2 A))] with c a b
      rw [a, b, PartialFieldEmb.map_perm _ _ (N.act.mem _ m), N.act.apply_apply _ _ m]
    all_goals replace a := R.curve.alg_of_expr a
    · replace b := R.curve.alg_of_expr b
      filter_upwards [h, k, good a, good b] with c h k s t using by simp [a, b, h, k, s, t]
    all_goals filter_upwards [h, good a] with c h s using by simp [a, h, s]
  have a n := R.curve.alg_of_expr (x n)
  filter_upwards [eventually_countable_forall.2 fun n => (key n).and (good (a n)), good h] with c k s
  refine tendsto_nhds_unique ((c.emb.tendsto_iff (.of_forall fun n => (k n).2.2.1) s.2.1).2 (((R.curve.tr u).tendsto_iff (.of_forall a) h).2 l)) ?_
  simp only [fun n => (k n).1]
  exact ((N.act u).tendsto_iff (.of_forall fun n => (k n).2.2.2) s.2.2).2 ((c.emb.tendsto_iff (.of_forall fun n => (k n).2.1) s.1).2 l)

variable [HasCopies L]

theorem tr_ext (h : N.field X) (u) : R.curve.tr u (R.ext X) = R.ext (N.act u X) := by
  have := R.ext.neBot_copies R.keeps R.swaps
  obtain ⟨c, a, b, e, d, d'⟩ := ((R.eventually_tr (R.alg h) u).and ((R.ext.eventually_fix X).and ((R.ext.eventually_fix (N.act u X)).and
    ((R.ext.eventually_dom (R.curve.tr u (R.ext X))).and (R.ext.eventually_dom (R.ext (N.act u X))))))).exists
  rw [← c.emb.eq_iff d d', a, b, e]

theorem alg_theta (t) : R.curve.Alg (R.ext (Θ.A t)) := R.alg (N.le (Θ.mem t))
theorem tr_theta (u t) : R.curve.tr u (R.ext (Θ.A t)) = R.ext (Θ.A (t + Z.pos u)) := by rw [R.tr_ext (N.le (Θ.mem t)), N.act_theta]

end Realisation

theorem Above.injective_theta (N : Above Θ Z) : Function.Injective Θ.A := by
  refine Function.Injective.of_lt_imp_ne fun s t l e => ?_
  have per : Function.Periodic Θ.A (t - s) := fun x => by
    have := congrArg (N.act (Z.real (x - s)) ·) e
    simp only [N.act_theta, Z.pos_real] at this
    convert this.symm using 2 <;> ring
  obtain ⟨C, h⟩ := Θ.ht_le
  obtain ⟨a, b, ne⟩ := Θ.exists_ne
  have lim : Tendsto (fun n : ℕ => C * Real.exp (a - n * (t - s))) atTop (𝓝 (C * 0)) := (Real.tendsto_exp_atBot.comp
    (tendsto_atBot_add_const_left _ a (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.2 l))))).const_mul C
  have n : Neutral (Θ.A a) := neutral_iff_le.2 ⟨(h a).1, mul_zero C ▸ ge_of_tendsto' lim fun n => per.sub_nat_mul_eq n ▸ (h _).2⟩
  exact ne (by simpa [n] using N.act_theta (Z.real (b - a)) a)

def Realisation.base [HasCopies L] {N : Cover Θ Z} {L' : Lin} [World L'] [Sheaves L'] [Places L'] (R : Realisation N L') : Curve L' .line where
  C := R.curve.C
  A t := R.ext (Θ.A (Flow.line.pos t))
  bdl t := R.ext.bdl_iff.2 (Θ.ht_le.choose_spec _).1
  continuous := R.ext.continuous.comp (Θ.uniformContinuous.continuous.comp Flow.line.continuous_pos)
  ht_le := Θ.ht_le.imp fun _ h t => (R.ext.ht_eq (h _).1).trans_le (h _).2
  injective _ _ e := Flow.line.ext (N.injective_theta (R.ext.eq_iff.1 e))
  rk_translate u n g z K k := by
    have a k := (R.curve.alg_perm (g := g k)).2 (R.alg_theta (Flow.line.pos (z k)))
    refine .trans ?_ (R.curve.rk_tr (Z.real (Flow.line.pos u)) _)
    rw [PHom.map_inf _ (R.curve.Alg.pi a) (R.curve.alg_of_const k), PHom.map_pi _ a]
    simp [R.tr_theta, k]
  σ := R.curve.σ.restrict fun _ => R.curve.reg_of_alg (R.alg_theta _)
  off _ := R.off _
  exists_generic := R.generic

end Integers
end GaussianFoundations
end
end

-- Integers/BoxFunction/Defs.lean
section
namespace GaussianFoundations.Integers

class SameBoxes : Prop where
  out {L : Lin} [World L] [HasCopies L] {Θ : Theta L} {Z : Flow} {N : Cover Θ Z} {L' : Lin} [World L'] [Sheaves L'] [Places L']
    (R : Realisation N L') [RegularDivisors L'] [MovingDivisors R.curve] [PurePlaces R.curve] [Graphs R.curve] [GraphBoxes R.curve]
    [MovingDivisors R.base] [PurePlaces R.base] [Graphs R.base] [GraphBoxes R.base] {m a b : ℝ} :
    0 ≤ m → 0 ≤ a → 0 ≤ b → GraphBoxes.ℓ R.curve m a b = GraphBoxes.ℓ R.base m a b

end GaussianFoundations.Integers
end

-- Integers/GaloisExtensions/ExactCovers.lean
section
namespace GaussianFoundations.Integers.Twist
open Rules
variable {L L' : Lin} [World L] [HasCopies L] [World L'] {ι : Type} [Finite ι]

theorem ext_smoothing (φ : Ext L L') (k : φ.Keeps) (s : (Neutral : Class L').HasSwaps) (b : ℝ) (A : L.Sub ι) (w : ℝ) :
    φ (smoothing b A w) = smoothing b (φ A) w := by
  have := φ.neBot_copies k s
  obtain ⟨c, d, a, e⟩ := ((φ.eventually_dom (smoothing b (φ A) w)).and ((φ.eventually_dom (φ A)).and (φ.eventually_fix A))).exists
  obtain ⟨y, l⟩ := c.ht_le d (subbundle_smoothing ..)
  have x := subbundle_smoothing b A w
  have down : hp b (φ A) w ≤ -ht (c (smoothing b (φ A) w)) - |b| * exc (c (smoothing b (φ A) w)) (c (φ A)) + w * rk (c (smoothing b (φ A) w)) := by
    rw [c.emb.exc_apply_apply d a, c.emb.rk_eq d, hp_eq]; gcongr
  rw [e] at down
  have up := le_hp (φ.bdl_iff.2 x) b (φ A) w
  have le := le_smoothing (b := b) (A := φ A) (w := w) (φ.bdl_iff.2 x)
  rw [φ.ht_eq x, φ.excess_hom_eq, φ.rk_eq, ← hp_eq] at up le
  exact eq_of_le_of_rk_le (le (down.trans (le_hp y b A w))) (by simpa [c.emb.rk_eq d] using rk_mono (le_smoothing y (up.trans down)))

theorem exact_cover [Sheaves L'] [Places L'] {Θ : Theta L} {Z : Flow} {N : Cover Θ Z} (R : Realisation N L') (C : Square L' Z) [C.Wide]
    (alg : C.Alg = R.curve.Alg) (tr : ∀ u (X : L'.Sub Unit), C.tr u X = R.curve.tr u X) {B : L.Sub Unit} (m : N.field B) (b w : ℝ) :
    N.field (smoothing b B w) ∧ ∀ u, N.act u (smoothing b B w) = smoothing (Z.exp u * b) (N.act u B) (Z.exp u * w) := by
  have a : C.Alg (R.ext B) := alg ▸ R.alg m
  have : N.field (smoothing b B w) :=
    R.ext.mem_of_above R.keeps R.swaps (R.alg_le_above (by rw [ext_smoothing _ R.keeps R.swaps, ← alg]; exact Square.alg_smoothing a b w))
  exact ⟨this, fun u => R.ext.eq_iff.1 (by
    rw [← R.tr_ext this, ext_smoothing _ R.keeps R.swaps, ext_smoothing _ R.keeps R.swaps, ← R.tr_ext m, ← tr, ← tr, Square.tr_smoothing a])⟩

end GaussianFoundations.Integers.Twist
end

-- CodesAndCurves/Rigidity/RankEstimatesPrice.lean
section
namespace GaussianFoundations.Probe
open Rules Sheaf Places Filter MeasureTheory
variable {L : Lin} [World L]

theorem Separate.prices {α : Type} [Infinite α] {V : α → L.Div} (s : Probe.Separate V) (d : ∀ i, ddeg (V i) = 1) : SmoothingHypothesisPrice L := by
  refine HasManyDisjointDivisors.prices (L := L) (P := ⊤) fun c p => ?_
  have e := Infinite.natEmbedding α
  have n i := smul_nonneg p.le (s.nonneg (e i))
  refine ⟨fun i => order (c • V (e i)), fun i j ne => ?_, fun i => ⟨by simp [integral_order (n i), d], fun _ => ideal (c • V (e i)), by simp,
    integrable_order _, .of_forall (order_nonneg _), by simp [sheafCorank, sat_ideal], by simp [lenMod_order (n i)],
    by simp [integral_order (n i), height_ideal (n i)]⟩⟩
  have z : ∫ v : L.Place, order (V (e i) ⊓ V (e j)) v = 0 := (integral_order (le_inf (s.nonneg _) (s.nonneg _))).trans (s.inf (e.injective.ne ne))
  filter_upwards [(integral_eq_zero_iff_of_nonneg (order_nonneg _) (integrable_order _)).1 z, order_inf (s.nonneg (e i)) (s.nonneg (e j)),
    order_smul (s.nonneg (e i)) p.le, order_smul (s.nonneg (e j)) p.le] with v z m a b
  rw [a, b]; exact (min_eq_iff.1 (m.symm.trans z)).imp (by simp +contextual) (by simp +contextual)

theorem Rich.prices {Z : Flow} {b : Bounds Z} {P : Class L} {A : Z → L.Sub Unit} (h : Rich b P A) : SmoothingHypothesisPrice L :=
  h.probes.elim fun p s => s.2.prices fun i => (p i).divisorDegree_part_univ

end GaussianFoundations.Probe
end

