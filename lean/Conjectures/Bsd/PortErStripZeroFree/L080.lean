import Conjectures.Bsd.PortErStripZeroFree.L073
import Conjectures.Bsd.PortErStripZeroFree.L079

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- CurveSquare/Cancellation/Main.lean
section
noncomputable section
namespace GaussianFoundations.Rules.Cancel
open Filter Topology MeasureTheory GaussianFoundations.Flow Factor
variable {L : Lin} [World L] {Z : Flow} {C : Square L Z} [C.Wide] {F G : Factor C} {J : C.Div} {α ψ R : Z → ℝ} {v w δ η : ℝ}

variable (C) in
theorem exists_mass_one : ∃ V, C.Fin V ∧ mass V = 1 :=
  (C.eventually_diagonal one_pos).exists.elim fun _ a => ⟨_, (a.fin.smul (inv_pos.2 a.mass_pos).le).1, by simp [a.mass_pos.ne']⟩

section
variable (d : Disjoint F.sites G.sites) (a : C.Diagonal δ α) (r : C.Fin R) (p : 0 ≤ w) (l : w ≤ G.width) (l₁ : w + mass R ≤ F.width)
include d a r p l l₁

theorem ht_diag_le : F.width * G.width * (ht (diag F G α R w) - comass R * rk (diag F G α R w)) ≤ w * C.E R := by
  have s := isSubbundlePair_bot (G.bundle_kernel_inf_truncation a.fin l).1
  have i := (HarderNarasimhanLattice.integrable_posPart_add (integrable_slopes s) w).mul_const (comass R)
  have k : F.width * ht (diag F G α R w) ≤ ∫ x, max (x + w) 0 * comass R + C.E R ∂slopes ⊥ (G.K α ⊓ G.T w) := by
    have neg := (slopesLe_iff_ae s).1 (slopesLe_bot _)
    rw [diag, F.ht_Γ_K r s.2 l₁, ← integral_const_mul]
    refine integral_mono_of_nonneg (neg.mono fun x h => ?_) (i.add (integrable_const _)) (neg.mono fun x h => ?_) <;>
      have k := F.bundle_kernel_inf_truncation r (by linarith : x + (w + mass R) ≤ F.width)
    · exact mul_nonneg F.width_pos.le (ht_nonneg k.1)
    · simpa only [← add_assoc, add_sub_cancel_right] using k.2
  have e : F.width * rk (diag F G α R w) = _ := F.rk_Γ_K (G.K α ⊓ G.T w) r.profile l₁
  rw [add_sub_cancel_right] at e
  rw [integral_add i (integrable_const _), integral_mul_const, ← h0_eq_integral s, ← e, integral_const, slopes_univ s, rk_bot, smul_eq_mul] at k
  have b := (G.rk_K_T a.fin.profile l).trans_le (max_le (sub_le_self _ a.mass_pos.le) p)
  have := G.width_pos; have := r.nonneg
  linear_combination G.width * k + C.E R * b

theorem le_h0_span (e : C.degree J = w - mass α) (f : C.Fin (R + ψ)) (v : ℝ) :
    mass α * C.V (R + ψ) (w + mass R) (comass R + v) - w * C.E R ≤
      F.width * G.width * (h0 ⊥ (span F G J α ψ R w) (comass R + v) - v * rk (diag F G α R w)) := by
  have n : Neutral (G.van J ⊓ G.T w) := by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))
  have b : Bdl (diag F G α R w) := by have := F.bundle_kernel_of_finite r; unfold diag; (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))
  have h : h0 ⊥ (first F G J ψ R w) (comass R + v) = _ :=
    ((adds_sub_sub (F.bundle_kernel_inf_truncation f l₁).1 n.1 F.indep).alike_left (Class.bot _) n).h0_eq _
  have rN := G.rk_van_T J l
  rw [e, sub_sub_cancel, max_eq_left a.mass_pos.le] at rN
  rw [h0_eq_peak, rk_bot] at h
  have u := subbundle_peak (first F G J ψ R w) (comass R + v); have le := peak_le (first F G J ψ R w) (comass R + v)
  generalize peak (first F G J ψ R w) _ = U at *
  have meet : U ⊓ diag F G α R w = ⊥ := by rw [eq_bot_iff, ← meet_right d a e l, diag_eq d]; unfold first at le; order
  have sum := rk_sup_add_inf U (diag F G α R w)
  rw [meet, rk_bot] at sum
  have k := le_h0_bot (A := span F G J α ψ R w) (Bdl.sup u b) (sup_le_sup_right (le_sup_of_le_left le) _) (comass R + v)
  have := F.width_pos; have := G.width_pos
  have hCongrHull := F.h0_K_T f.1 l₁ (comass R + v)
  have hSpanProduct := congr($rN * $hCongrHull)
  linear_combination F.width * G.width * (k + ht_sup_le u b - (comass R + v) * sum - h) + ht_diag_le d a r p l l₁ -
    hSpanProduct

end

variable [C.Subadditive]

theorem V_add_le (f : C.Fin ψ) (m : mass ψ < w) (p : 0 ≤ v) (hη : 0 < η) :
    ∃ c ≥ 0, ∀ R, C.Fin R → C.V (R + ψ) (w + mass R) (comass R + v) ≤ C.V ψ w v + c * C.E R + η := by
  have pw := (mass_nonneg f.profile).trans m.le
  obtain ⟨G, l⟩ := C.exists_wide w
  obtain ⟨V, fin, one⟩ := exists_mass_one C
  obtain ⟨θ, hθ, upper⟩ := h0_span_le G f m l p hη
  obtain ⟨α, rank, a, small⟩ := ((rk_span_le G f m l fin one hθ).and <| (C.eventually_diagonal one_pos).and <|
    C.eventually_mass_le ((mass_nonneg f.profile).trans_lt m)).exists
  have pα := a.mass_pos
  refine ⟨2 * w / mass α, by positivity, fun R r => le_of_mul_le_mul_left ?_ pα⟩
  obtain ⟨F, l₁, d⟩ := C.exists_factor G.countable (w + mass R)
  obtain ⟨y, rank⟩ := (rank d.symm r l₁).exists
  have e : C.degree (C.graph y ((w - mass α) • V)) = w - mass α := by
    rw [C.degree_graph y (fin.profile.smul (sub_nonneg.2 small)), mass_smul, one, mul_one]
  linear_combination upper d.symm a e r l₁ rank + le_h0_span d.symm a r pw l l₁ e (Square.Subadditive.out r f).1 v -
    C.E R * mul_div_cancel₀ (2 * w) pα.ne'

instance cancels : C.Cancels where
  out {ψ} f ε hε := by
    obtain ⟨a, p, a', p', k⟩ : ∃ a ≥ 0, ∃ a' ≥ 0, C.E ψ - ε / 3 < C.defect ψ a a' := by
      by_contra! h; linarith [Square.E_le h]
    replace k := k.trans_le (C.defect_mono f.1 p p' (lt_add_one a).le le_rfl)
    have q : 0 < ε / 3 := by positivity
    obtain ⟨c, hc, h⟩ := V_add_le f (by linarith : _ < mass ψ + (a + 1)) (add_nonneg (comass_nonneg f.profile) p') q
    obtain ⟨δ, hδ, small⟩ := exists_pos_mul_lt q c
    refine ⟨δ, hδ, fun R r e => ?_⟩
    have low := (Square.Subadditive.out f r).1.defect_le (by linarith : 0 ≤ a + 1) p'
    rw [Square.defect] at low k
    rw [mass_add f.profile r.profile, comass_add f.profile r.profile, add_right_comm, add_comm (comass ψ), add_assoc (comass R)] at low
    simp only [add_comm _ ψ] at h
    linear_combination low + k + h R r + c * e + small

end GaussianFoundations.Rules.Cancel
end
end

-- CodesAndCurves/Rigidity/SlopeLimits.lean
section
noncomputable section
namespace GaussianFoundations.Rigid
end GaussianFoundations.Rigid
section
open GaussianFoundations GaussianFoundations.Rigid
open Lin.Sub Rules Filter Topology MeasureTheory
variable {L : Lin} [World L] {ι : Type} [Finite ι] {a b t : ℝ}

structure GaussianFoundations.Rigid.High (Y' Y : L.Sub ι) (a : ℝ) : Prop where
  subq : IsSubbundlePair Y' Y
  ge : SlopesGe 0 Y' Y a

namespace GaussianFoundations.Rigid.High
end GaussianFoundations.Rigid.High
section
open GaussianFoundations GaussianFoundations.Rigid GaussianFoundations.Rigid.High
variable {X X' Y Y' : L.Sub ι}

theorem GaussianFoundations.Rigid.High.bundle_of_high (h : High Y' Y a) : Bdl Y := h.1.2
theorem GaussianFoundations.Rigid.High.self (h : Bdl Y) (a : ℝ) : High Y Y a := ⟨⟨h, h, le_rfl⟩, .self 0 Y a⟩
theorem GaussianFoundations.Rigid.High.mono (h : High Y' Y a) (l : b ≤ a) : High Y' Y b := ⟨h.1, h.2.mono l⟩
theorem GaussianFoundations.Rigid.High.sup (h : High Y' Y a) (k : High X' X a) : High (Y' ⊔ X') (Y ⊔ X) a := ⟨h.1.sup k.1, h.2.sup k.2 h.1 k.1⟩
theorem GaussianFoundations.Rigid.High.trans (h : High Y' X a) (k : High X Y a) : High Y' Y a := ⟨⟨h.1.1, k.1.2, h.1.3.trans k.1.3⟩, h.2.trans k.2 h.1 k.1⟩
theorem GaussianFoundations.Rigid.High.quot (h : High Y' Y a) (l : Y' ≤ X) (s : IsSubbundlePair X Y) : High X Y a := ⟨s, h.2.quot l⟩
protected theorem GaussianFoundations.Rigid.High.perm (h : High Y' Y a) (g) : High (perm g Y') (perm g Y) a := ⟨h.1.perm g, h.2.perm h.1 g⟩
protected theorem GaussianFoundations.Rigid.High.step (h : IsSubbundlePair Y' Y) (a : ℝ) : High Y' (step Y' Y a) a := ⟨subquotient_left_step h a, slopesGe_step h a⟩
theorem GaussianFoundations.Rigid.High.sup_right (h : High Y' Y a) (x : Bdl X) (l : Y' ≤ X) : High X (Y ⊔ X) a := by simpa [l] using h.sup (self x a)
theorem GaussianFoundations.Rigid.High.ht_le (h : High Y' Y a) : a * (rk Y - rk Y') ≤ ht Y' - ht Y := slopesGe_zero.1 h.2 _ h.1.1 le_rfl h.1.3

theorem GaussianFoundations.Rigid.High.of_tendsto {β : Type*} {l : Filter β} [l.NeBot] {Z : β → L.Sub ι} {c : β → ℝ} (z : Tendsto Z l (𝓝 Y)) (t : Tendsto c l (𝓝 a))
    (h : ∀ᶠ n in l, High Y' (Z n) (c n)) : High Y' Y a := by
  have k X (x : Bdl X) (l' : Y' ≤ X) (le : X ≤ Y) : Bdl Y ∧ ht Y ≤ ht X - a * (rk Y - rk X) := by
    have z : Tendsto (Z · ⊔ X) l (𝓝 Y) := by simpa [le] using z.sup_nhds (tendsto_const_nhds (x := X))
    refine bdl_and_height_le_of_tendsto z ((t.mul (((continuous_rk.tendsto _).comp z).sub_const _)).const_sub _) (h.mono fun n h => ?_).frequently
    exact ⟨Bdl.sup h.bundle_of_high x, le_sub_comm.1 (h.sup_right x l').ht_le⟩
  have y := h.exists.choose_spec.1.1
  have le := ge_of_tendsto z (h.mono fun _ h => h.1.3)
  exact ⟨⟨y, (k _ y le_rfl le).1, le⟩, slopesGe_zero.2 fun X x l' l => le_sub_comm.1 (k X x l' l).2⟩

theorem GaussianFoundations.Rigid.High.of_lt (h : ∀ b < a, High Y' Y b) : High Y' Y a :=
  of_tendsto (l := 𝓝[<] a) tendsto_const_nhds (tendsto_id.mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall h)

end

variable {A I X Y Y' : L.Sub Unit}

theorem GaussianFoundations.Rigid.rk_layer (i' : Indep Y' A) (i : Indep Y A) (l : Y' ≤ Y) : rk (Y' ⊔ A ⊓ Y) = rk Y' + rk A * (rk Y - rk Y') := by
  simpa using rk_layer_pow i.symm i'.symm l

theorem GaussianFoundations.Rigid.price_deg_le_ht_add_hp_add_exc (p : SmoothingHypothesisPrice L) (i' : Indep Y' A) (i : Indep Y A) (h : High Y' Y 0) (k : SlopesLe 0 Y' Y t) (t0 : 0 ≤ t) (x : IsSubbundlePair Y' X)
    (l : X ≤ Y) (b w : ℝ) :
    ht Y' - ht X + w * (rk X - rk Y') ≤ rk A * (ht Y' - ht Y) + (rk Y - rk Y') * hp b A w + (|b| + t + 1) * exc X (Y' ⊔ A) := by
  let f S := ht S - ht (X ⊔ S) + w * (rk (X ⊔ S) - rk S) - rk A * ht S + rk S * hp b A w - (|b| + t + 1) * exc X (S ⊔ A)
  suffices f (step Y' Y (t + 1)) ≤ f (step Y' Y 0) by
    rw [step_eq_left h.1 k (lt_add_one t), (step_eq_right h.1).2 h.2] at this
    simp only [f, sup_eq_left.2 x.3, sup_eq_right.2 l, excess_eq_zero₂.2 (le_sup_of_le_left l)] at this; linarith
  refine HarderNarasimhanLattice.le_of_increments (f := fun s => f (step Y' Y s)) (m := fun s => -rk (step Y' Y s)) (by linarith) fun s s' s0 le s1 => ?_
  have q := subquotient_step_step_of_le h.1 le
  have low := ((High.step h.1 s).quot (le_step h.1 s') q).ht_le
  have up := ((slopesLe_step h.1 s').sub (step_le h.1 s)).h0_eq (w := -s') q (by simp)
  have j := i'.step i h.1 s; have j' := i'.step i h.1 s'
  generalize step Y' Y s = S at *; generalize step Y' Y s' = S' at *
  have bX := Bdl.sup x.2 q.1; have le' := q.3
  have q' : IsSubbundlePair S' ((X ⊔ S') ⊓ S) := ⟨q.1, Bdl.inf bX q.2, by order⟩
  have main := (le_h0 q' q'.2 q'.3 le_rfl _).trans (p q j' j q'.3 inf_le_right b (-s') w)
  have e : X ⊔ S' ⊔ S = X ⊔ S := by order
  have h₁ := ht_sup_add_inf bX q.2; have h₂ := rk_sup_add_inf (X ⊔ S') S
  have h₃ : exc ((X ⊔ S') ⊓ S) (S' ⊔ A) + exc X (S ⊔ A) ≤ exc X (S' ⊔ A) := by
    have := rk_sup_add_inf (X ⊔ (S' ⊔ A)) (S ⊔ A)
    rw [show X ⊔ (S' ⊔ A) ⊔ (S ⊔ A) = X ⊔ (S ⊔ A) by order] at this
    unfold exc; linarith [rk_mono (by order : (X ⊔ S') ⊓ S ⊔ (S' ⊔ A) ≤ (X ⊔ (S' ⊔ A)) ⊓ (S ⊔ A))]
  have h₄ : rk ((X ⊔ S') ⊓ S) - exc ((X ⊔ S') ⊓ S) (S' ⊔ A) ≤ rk (S' ⊔ A ⊓ S) := by
    rw [excess_eq_rank_sub_rank_inf₂, sub_sub_cancel, ← sup_inf_assoc_of_le _ le']; exact rk_mono (by order)
  rw [e] at h₁ h₂; rw [rk_layer j' j le'] at h₄
  dsimp only [f]
  linear_combination main + up + h₁ - w * h₂ + mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ |b| + t + 1) +
    mul_le_mul_of_nonneg_left h₄ (s0.trans le) + mul_le_mul_of_nonneg_right s1 (exc_nonneg ((X ⊔ S') ⊓ S) (S' ⊔ A)) +
    mul_le_mul_of_nonneg_left low (rk_nonneg A) +
    mul_le_mul_of_nonneg_right (rk_le_one A) (mul_nonneg (sub_nonneg.2 le) (sub_nonneg.2 (rk_mono le')))

theorem GaussianFoundations.Rigid.high_of_near (p : SmoothingHypothesisPrice L) (t0 : 0 ≤ t) (h : ∀ η > 0, ∃ Y' Y X, Indep Y' A ∧ Indep Y A ∧ rk Y' < rk Y ∧ High Y' Y 0 ∧
    SlopesLe 0 Y' Y t ∧ High Y' X (-a) ∧ X ≤ Y ∧ dist X (Y' ⊔ A ⊓ Y) ≤ η * (rk Y - rk Y')) : High ⊥ A (-(a + t)) := by
  suffices k : Bdl A ∧ ht A ≤ (a + t) * rk A - h0 ⊥ A (a + t) from ⟨isSubbundlePair_bot k.1, (slopesGe_iff (isSubbundlePair_bot k.1)).2 (by
    have := h0_sub_h1 ⊥ A (a + t); simp only [neg_neg, ht_bot, rk_bot] at this ⊢; linarith)⟩
  refine subbundle_of_h0_bound ((eventually_ge_atTop a).mono fun w hw => le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨b, hb⟩ := exists_hp_le A w (half_pos hε)
  obtain ⟨η, hη, small⟩ := exists_pos_mul_lt (half_pos hε) (w - a + (|b| + t + 1))
  obtain ⟨Y', Y, X, i', i, r, y, k, x, l, near⟩ := h η hη
  have j {Y : L.Sub Unit} : Indep Y A → Indep (peak A (a + t)) Y := fun ⟨S, o, o'⟩ => Indep.symm ⟨S, o, on_peak o' _⟩
  have j' := j i'; replace j := j i
  have bA := subbundle_peak A (a + t); have lA := peak_le A (a + t)
  rw [h0_eq_peak A (a + t)]
  generalize peak A (a + t) = A' at *
  have d := (adds_layer (isSubbundlePair_bot bA) y.1).ht_eq
  simp only [pow_unit, bot_inf_eq, sup_bot_eq, ht_bot, rk_bot] at d
  replace x := x.sup_right (Bdl.sup y.1.1 (Bdl.inf bA y.1.2)) le_sup_left
  have le := y.1.3
  have main := price_deg_le_ht_add_hp_add_exc p i' i y k t0 ⟨y.1.1, x.bundle_of_high, by order⟩ (by order) b w
  have h₁ := x.ht_le
  have h₂ : exc (X ⊔ (Y' ⊔ A' ⊓ Y)) (Y' ⊔ A) ≤ η * (rk Y - rk Y') := by
    grw [excess_sup_le₂, excess_eq_zero₂.2 (by order : Y' ⊔ A' ⊓ Y ≤ Y' ⊔ A), add_zero, ← near, ← excess_le_dist₂]; exact excess_mono₃ le_rfl (sup_le_sup le_rfl inf_le_left)
  have h₃ : rk (Y' ⊔ A ⊓ Y) - η * (rk Y - rk Y') ≤ rk (X ⊔ (Y' ⊔ A' ⊓ Y)) := by
    linarith [neg_le_of_abs_le (abs_rk_sub_le X (Y' ⊔ A ⊓ Y)), rk_mono (le_sup_left : X ≤ X ⊔ (Y' ⊔ A' ⊓ Y))]
  rw [rk_layer j'.symm j.symm le] at h₁; rw [rk_layer i' i le] at h₃
  replace r := sub_pos.2 r
  refine le_of_mul_le_mul_left ?_ r
  have h₄ := slopesLe_zero.1 k Y y.1.2 le le_rfl
  linear_combination main - d + h₁ + mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ |b| + t + 1) + mul_le_mul_of_nonneg_left h₃ (sub_nonneg.2 hw) +
    mul_le_mul_of_nonneg_left h₄ (sub_nonneg.2 (rk_mono lA)) + mul_le_mul_of_nonneg_left (add_le_add hb small.le) r.le

theorem GaussianFoundations.Rigid.high_of_jets (p : SmoothingHypothesisPrice L) (t0 : 0 ≤ t) (h : ∀ η > 0, ∃ S N, Indep S A ∧ Bdl S ∧ Neutral N ∧ rk S < 1 ∧ ht S ≤ (t + η) * (1 - rk S) ∧
    dist (N ⊔ S) (A ⊔ S) ≤ η * (1 - rk S)) : High ⊥ A (-t) := by
  refine .of_lt fun b l => ?_
  obtain ⟨δ, hδ, rfl⟩ : ∃ δ > 0, b = -(0 + (t + 2 * δ)) := ⟨(-t - b) / 2, by linarith, by ring⟩
  have t' : 0 < t + 2 * δ := by positivity
  refine high_of_near p t'.le fun η hη => ?_
  obtain ⟨S, N, i, s, n, r, hS, near⟩ := h (min δ (η * δ / (t + 2 * δ))) (by positivity)
  replace s := isSubbundlePair_top s; replace r := sub_pos.2 r
  have m := (mul_step_le_ht s (t + 2 * δ)).trans hS
  grw [min_le_left] at m; grw [min_le_right] at near
  have q := subquotient_step_right s (t + 2 * δ)
  refine ⟨_, ⊤, _, i.step .top_left s _, .top_left, by simp; nlinarith, ⟨q, slopesGe_top _⟩, slopesLe_step s _,
    High.sup_right ⟨isSubbundlePair_bot n.1, by simpa using slopesGe_neutral n ⊥⟩ q.1 bot_le, le_top, ?_⟩
  have := dist_sup_sup (N ⊔ S) (step S ⊤ (t + 2 * δ)) (A ⊔ S) (step S ⊤ (t + 2 * δ))
  rw [sup_assoc, sup_assoc, sup_eq_right.2 (le_step s _), dist_self, add_zero, sup_comm A] at this
  grw [inf_top_eq, this, near, div_mul_eq_mul_div, div_le_iff₀ t', rk_top, Nat.card_unique]
  linear_combination η * m

theorem GaussianFoundations.Rigid.adds_twist (h : IsSubbundlePair Y' Y) (b : Bdl I) (i' : Indep Y' I) (i : Indep Y I) : Adds Y' Y ⊥ I Y' (Y' ⊔ Y ⊓ I) := by
  have p := adds_pow_sub h b; have q := (adds_pow_quot h b).ht_eq; have l := h.3
  simp only [pow_unit] at p q
  refine p.alike (alike_of_sup_inf p.isSubbundlePair_tensor ⟨h.1, Bdl.sup h.1 p.isSubbundlePair_tensor.2, le_sup_left⟩ (sup_comm ..) (by order) ?_)
  have := p.ht_eq; simp at this q; linarith

theorem GaussianFoundations.Adds.cancel {I' Z Z' : L.Sub Unit} (p : Adds Y' Y I' I Z' Z) (y : IsSubbundlePair Y' Y) (i : IsSubbundlePair I' I) (h : SlopesGe 0 Z' Z (a + b)) :
    SlopesGe 0 Y' Y a ∨ SlopesGe 0 I' I b := by
  rw [slopesGe_iff_ae p.isSubbundlePair_tensor, p.slopes_eq] at h
  rw [slopesGe_iff_ae y, slopesGe_iff_ae i, or_iff_not_imp_right]
  refine fun n => (Measure.ae_ae_of_ae_prod (ae_of_ae_map (by fun_prop) h)).mono fun x h => not_lt.1 fun l => n (h.mono fun y h => ?_)
  dsimp only at h; linarith

end
end
end

-- CodesAndCurves/Rigidity/ImageSlopes.lean
section
noncomputable section
namespace GaussianFoundations.Rigid
open Lin.Sub Rules Filter Topology
variable {L K : Lin} [World L] [World K] {Z : Flow} {C : Square L Z} {ι : Type} [Finite ι] {φ : PartialRankEmbedding C.Alg K} {Y Y' : L.Sub Unit}
  {a b d s t v w : ℝ}

structure IsImage {P : Class L} (N : Class L) (φ : PartialRankEmbedding P K) : Prop where
  map_perm {ι : Type} [Finite ι] (g) {X : L.Sub ι} : P X → φ (perm g X) = perm g (φ X)
  neutral {ι : Type} [Finite ι] {X : L.Sub ι} : N X → Neutral (φ X)

namespace IsImage
variable {P N : Class L} {φ : PartialRankEmbedding P K} {κ : Type} [Finite κ] {X : L.Sub ι} {Y : L.Sub κ}

theorem on (H : IsImage N φ) {S} (x : P X) : On S X → On S (φ X) := fun ⟨T, l, c, e⟩ => ⟨T, l, c, fun g h => by rw [← H.map_perm g x, e g h]⟩
theorem indep (H : IsImage N φ) (x : P X) (y : P Y) : Indep X Y → Indep (φ X) (φ Y) := fun ⟨S, o, o'⟩ => ⟨S, H.on x o, H.on y o'⟩

end IsImage

def Bounds (φ : PartialRankEmbedding C.Alg K) (w t : ℝ) : Prop := ∀ ⦃B : L.Sub Unit⦄, C.Alg B → High ⊥ B (-w) → High ⊥ (φ B) (-t)

namespace Bounds

theorem mono (h : Bounds φ w s) (l : v ≤ w) (l' : s ≤ t) : Bounds φ v t := fun _ a k => (h a (k.mono (neg_le_neg l))).mono (neg_le_neg l')

theorem nonneg (h : Bounds φ w t) (p : 0 ≤ w) : 0 ≤ t := by
  simpa using (h C.Alg.top (.mono ⟨isSubbundlePair_bot Bdl.top, slopesGe_top _⟩ (neg_nonpos.2 p))).ht_le

theorem of_tendsto {β : Type*} {l : Filter β} {c : β → ℝ} (k : Tendsto c l (𝓝 t)) (h : ∃ᶠ n in l, Bounds φ w (c n)) : Bounds φ w t :=
  have := frequently_iff_neBot.1 h
  fun _ a b => .of_tendsto (l := l ⊓ 𝓟 {n | Bounds φ w (c n)}) tendsto_const_nhds (k.neg.mono_left inf_le_left)
    (eventually_inf_principal.2 (.of_forall fun _ h => h a b))

theorem twist (H : IsImage C.Const φ) (h : Bounds φ w t) (k : Bounds φ b v) (n : ¬Bounds φ b s) (y' : C.Alg Y') (y : C.Alg Y) (u' : High ⊥ Y' (-w))
    (u : High Y' Y (b - w)) (p : 0 ≤ b) : High (φ Y') (φ Y) (s - t) := by
  have q : IsSubbundlePair (φ Y') (φ Y) := ⟨(h y' u').bundle_of_high, (h y (u'.trans (u.mono (by linarith)))).bundle_of_high, φ.mono y' y u.1.3⟩
  refine ⟨q, by_contra fun m => n fun B a hB => ?_⟩
  obtain ⟨g, i⟩ := exists_indep (Y'.prod Y) B
  obtain ⟨i', i⟩ := i.of_prod
  suffices High ⊥ (φ (perm g B)) (-s) by simpa [H.map_perm g a] using this.perm g⁻¹
  replace hB : High ⊥ (perm g B) (-b) := by simpa using hB.perm g
  replace a := C.copious_alg.perm g a
  generalize perm g B = I at *
  have P := adds_twist u.1 hB.bundle_of_high i' i
  have Q := adds_twist q (k a hB).bundle_of_high (H.indep y' a i') (H.indep y a i)
  have R := h (C.Alg.sup y' (C.Alg.inf y a)) (u'.trans ⟨P.isSubbundlePair_tensor, (P.ge u.2 hB.2).mono (by linarith)⟩)
  rw [φ.map_sup y' (C.Alg.inf y a), φ.map_inf y a] at R
  exact ⟨(k a hB).1, (Q.cancel q (k a hB).1 ((R.2.quot bot_le).mono (by linarith))).resolve_left m⟩

theorem divide (H : IsImage C.Const φ) (p : 0 ≤ w) (n : ℕ) (h : Bounds φ ((n + 1) * w) ((n + 1) * t)) : Bounds φ w t := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    refine by_contra fun m => m (ih fun B a b => ?_)
    have := h.twist H (h.mono (le_mul_of_one_le_left p (le_add_of_nonneg_left (by positivity))) le_rfl) m C.Alg.bot a (.self Bdl.bot _)
      (b.mono (by push_cast; linarith)) p
    rw [PHom.map_bot] at this; exact this.mono (by push_cast; linarith)

theorem shrink (H : IsImage C.Const φ) (h : Bounds φ w t) (p : 0 < v) (l : v < w) : Bounds φ v (t / (w - v) * v) := by
  obtain ⟨n, e⟩ := Nat.exists_eq_add_one.2 (Nat.floor_pos.2 ((one_le_div p).2 l.le))
  obtain ⟨h₁, h₂⟩ := (Nat.floor_eq_iff (div_pos (p.trans l) p).le).1 e
  rw [le_div_iff₀ p] at h₁; rw [div_lt_iff₀ p] at h₂; push_cast at h₁ h₂
  refine divide H p.le n (h.mono h₁ ?_)
  rw [mul_left_comm, div_mul_eq_mul_div, le_div_iff₀ (sub_pos.2 l)]
  exact mul_le_mul_of_nonneg_left (by linarith) (h.nonneg (p.trans l).le)

end Bounds

structure Ratio (φ : PartialRankEmbedding C.Alg K) (d : ℝ) : Prop extends IsImage C.Const φ where
  bounds {w t : ℝ} : 0 < w → (Bounds φ w t ↔ d * w ≤ t)

namespace Ratio
variable (R : Ratio φ d)
include R

theorem nonneg : 0 ≤ d := by simpa using ((R.bounds one_pos).2 le_rfl).nonneg zero_le_one

private theorem high_of_high (y' : C.Alg Y') (y : C.Alg Y) (u' : High ⊥ Y' v) (u : High Y' Y a) : High (φ Y') (φ Y) (d * a) := by
  obtain ⟨b, p, q, r⟩ := ((eventually_gt_atTop 0).and ((eventually_gt_atTop a).and (eventually_gt_atTop (a - v)))).exists
  refine .of_lt fun s l => ?_
  simpa using ((R.bounds (sub_pos.2 q)).2 le_rfl).twist (s := s + d * (b - a)) R.1 ((R.bounds p).2 le_rfl) (by rw [R.bounds p]; linarith) y' y
    (u'.mono (by linarith)) (by simpa) p.le

variable [C.Wide]

theorem high (y' : C.Alg Y') (y : C.Alg Y) (k : Bdl (φ Y')) (u : High Y' Y a) : High (φ Y') (φ Y) (d * a) := by
  refine .of_tendsto (l := 𝓝[<] a) tendsto_const_nhds ((tendsto_id.mono_left nhdsWithin_le_nhds).const_mul d)
    (eventually_nhdsWithin_of_forall fun b (l : b < a) => ?_)
  have o := isSubbundlePair_bot u.1.1
  have q m : IsSubbundlePair (step ⊥ Y' m) Y := ⟨bundle_step o m, u.bundle_of_high, (step_le o m).trans u.1.3⟩
  have x' := C.alg_step C.Alg.bot y' o
  have x m := C.alg_step (x' m) y (q m) b
  have T : Tendsto (fun v => step (step ⊥ Y' (a - 2 * v)) Y b) atTop (𝓝 Y) := by
    have T {c : ℝ} (p : 0 < c) := (tendsto_h1 o).comp (tendsto_atTop_add_const_right _ (-a) (tendsto_id.const_mul_atTop p))
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (by simp) ((eventually_ge_atTop 0).mono fun v p => ?_)
      (by simpa only [mul_zero, add_zero, zero_div] using ((T two_pos).add ((T one_pos).const_mul 2)).div_const (a - b)))
    have s := subquotient_step_right o (a - 2 * v)
    have e := h1_step o (a - 2 * v)
    rw [neg_sub, sub_eq_add_neg _ a] at e
    rw [dist_of_le (step_le (q _) b), le_div_iff₀ (sub_pos.2 l)]; dsimp only [Function.comp, id]
    linarith [mul_quot_step_le (q (a - 2 * v)) b (-a), h1_subadd s u.1 (-a), u.2.h1_eq (w := -a) u.1 (by simp), h0_sub_h1 (step ⊥ Y' (a - 2 * v)) Y' (-a),
      (slopesLe_step o _).h0_eq (w := -a) s (by linarith), mul_quot_step_le o (a - 2 * v) (1 * v + -a)]
  replace T := ((φ.tendsto_iff (.of_forall fun _ => x _) y).2 T).sup_nhds (tendsto_const_nhds (x := φ Y'))
  rw [sup_eq_left.2 (φ.mono y' y u.1.3)] at T
  exact .of_tendsto T tendsto_const_nhds (.of_forall fun v =>
    (R.high_of_high (x' _) (x _) (.step o _) (.step (q _) b)).sup_right k (φ.mono (x' _) y' (step_le o _)))

private theorem tail (y' : C.Alg Y') (y : C.Alg Y) (h : IsSubbundlePair Y' Y) {X} (x : IsSubbundlePair (φ Y') X) (l : X ≤ φ Y) (t : ℝ) :
    Bdl (φ Y) ∧ ht (φ Y) ≤ ht X + d * t * (rk (φ Y) - rk X) + d * h1 Y' Y t := by
  have s := C.alg_step y' y h
  have k a := R.high y' (s a) x.1 (.step h a)
  have T := ((φ.tendsto_iff (.of_forall s) y).2 (tendsto_step_atBot h)).sup_nhds (tendsto_const_nhds (x := X))
  rw [sup_eq_left.2 l] at T
  refine bdl_and_height_le_of_tendsto T ((((((continuous_rk.tendsto _).comp T).sub_const _).const_mul _).const_add _).add_const _)
    ((eventually_le_atBot (-t)).mono fun a le => ⟨Bdl.sup (k a).bundle_of_high x.2, ?_⟩).frequently
  let g S := d * (ht S - t * rk S) - (ht (φ S ⊔ X) - d * t * rk (φ S ⊔ X))
  have : g (step Y' Y (-t)) ≤ g (step Y' Y a) := by
    refine HarderNarasimhanLattice.le_of_increments (f := fun a => g (step Y' Y a)) (m := fun a => -d * rk (step Y' Y a)) le fun a b _ le lt => ?_
    have q := subquotient_step_step_of_le h le; have le' := φ.mono (s b) (s a) q.3
    have h₁ := ((R.high (s b) (s a) (k b).bundle_of_high ((High.step h a).quot (le_step h b) q)).sup (.self x.2 _)).ht_le
    have h₂ := slopesLe_zero.1 (slopesLe_step h b) _ q.2 q.3 (step_le h a)
    have h₃ := excess_sup_right_le (φ (step Y' Y a)) (φ (step Y' Y b)) X
    rw [excess_of_ge₂ le', excess_of_ge₂ (sup_le_sup_right le' X), φ.rk_eq (s a), φ.rk_eq (s b)] at h₃
    dsimp only [g]
    linear_combination h₁ + mul_le_mul_of_nonneg_left h₂ R.nonneg + mul_le_mul_of_nonneg_left h₃ (mul_nonneg R.nonneg (sub_nonneg.2 (le.trans lt)))
  have h₁ := ((k (-t)).sup_right x.2 x.3).ht_le
  have h₂ : ht (step Y' Y a) - t * rk (step Y' Y a) - (ht (step Y' Y (-t)) - t * rk (step Y' Y (-t))) ≤ h1 Y' Y t := by
    have := h1_step h (-t); rw [neg_neg] at this
    linarith [ht_step_le_right h a, mul_le_mul_of_nonneg_right le (sub_nonneg.2 (rk_mono (step_le h a)))]
  dsimp only [g, Function.comp] at this ⊢; linarith [mul_le_mul_of_nonneg_left h₂ R.nonneg]

theorem bundle_image_of_algebraic (y : C.Alg Y) (b : Bdl Y) : Bdl (φ Y) := (R.tail (X := ⊥) C.Alg.bot y (isSubbundlePair_bot b) (by simpa using isSubbundlePair_bot Bdl.bot) bot_le 0).1

theorem isSubbundlePair_image_of_algebraic (y' : C.Alg Y') (y : C.Alg Y) (h : IsSubbundlePair Y' Y) : IsSubbundlePair (φ Y') (φ Y) := ⟨R.bundle_image_of_algebraic y' h.1, R.bundle_image_of_algebraic y h.2, φ.mono y' y h.3⟩

theorem ht_eq (y : C.Alg Y) (b : Bdl Y) : ht (φ Y) = d * ht Y := by
  have k {Y' Y : L.Sub Unit} (y' : C.Alg Y') (y : C.Alg Y) (h : IsSubbundlePair Y' Y) : ht (φ Y) - ht (φ Y') + d * (ht Y' - ht Y) ≤ d * 0 := by
    refine ge_of_tendsto' ((tendsto_h0 h).const_mul d) fun t => ?_
    have := (R.tail y' y h (R.isSubbundlePair_image_of_algebraic y' y' ⟨h.1, h.1, le_rfl⟩) (φ.mono y' y h.3) t).2
    rw [φ.rk_eq y, φ.rk_eq y'] at this; linear_combination this - d * h0_sub_h1 Y' Y t
  have h₁ := k C.Alg.bot y (isSubbundlePair_bot b); have h₂ := k y C.Alg.top (isSubbundlePair_top b)
  simp at h₁ h₂; linarith

theorem h0_eq (y' : C.Alg Y') (y : C.Alg Y) (h : IsSubbundlePair Y' Y) (t : ℝ) : h0 (φ Y') (φ Y) (d * t) = d * h0 Y' Y t := by
  have q := R.isSubbundlePair_image_of_algebraic y' y h
  refine le_antisymm (h0_le q fun X x l' l => ?_) ?_
  · linear_combination (R.tail y' y h ⟨q.1, x, l'⟩ l t).2 - d * h0_sub_h1 Y' Y t + R.ht_eq y' h.1 - R.ht_eq y h.2 + d * t * (φ.rk_eq y - φ.rk_eq y')
  · have s := C.alg_step y' y h (-t); have b := bundle_step h (-t); have e := h0_step h (-t)
    rw [neg_neg] at e
    linear_combination le_h0 q (R.bundle_image_of_algebraic s b) (φ.mono y' s (le_step h _)) (φ.mono s y (step_le h _)) (d * t) + d * e - R.ht_eq y' h.1 + R.ht_eq s b +
      d * t * (φ.rk_eq y' - φ.rk_eq s)

end Ratio
end GaussianFoundations.Rigid
end
end

-- CodesAndCurves/Rigidity/HeightBound.lean
section
noncomputable section
namespace GaussianFoundations.Rigid
open Rules Filter Topology Set Metric GaussianFoundations.Flow
variable {L K : Lin} [World L] [World K] {Z : Flow} {C : Square L Z} {φ : PartialRankEmbedding C.Alg K} {F : GaussianFoundations.Rules.Factor C} {B : L.Sub Unit} {α χ ψ : Z → ℝ} {u : Z}
  {c t w δ η : ℝ}

structure Tame (φ : PartialRankEmbedding C.Alg K) (F : GaussianFoundations.Rules.Factor C) (c : ℝ) : Prop extends IsImage C.Const φ where
  pos : 0 < c
  high {ψ h w} : C.Bump ψ → 0 < h → c * h ≤ w → w ≤ F.width → ∀ u, High ⊥ (φ (F.K (h • Z.shift u ψ) ⊓ F.T w)) (-(c * h * Z.exp u))

theorem eventually_mul_le (c : ℝ) (p : 0 < w) : ∀ᶠ h in 𝓝[>] 0, c * h ≤ w :=
  (((continuous_const_mul c).tendsto' 0 0 (mul_zero c)).eventually_le_const p).filter_mono nhdsWithin_le_nhds

theorem smul_sup_profile (p : 0 < t) : t • (χ ⊔ ψ) = t • χ ⊔ t • ψ := funext fun _ => mul_max_of_nonneg _ _ p.le

theorem eventually_thin (o : IsOpenProfile α) (p : 0 < δ) (n : ∀ σ, α σ ≠ 0 → dist σ u ≤ δ) : ∀ᶠ h : ℝ in 𝓝[>] 0, Thin δ u (h • α) := by
  obtain ⟨M, b⟩ := o.bdd
  filter_upwards [eventually_mul_le M p, self_mem_nhdsWithin] with h l (q : 0 < h)
  exact ⟨o.profile.smul q.le, fun σ => by have := b ⟨σ, rfl⟩; change h * _ ≤ _; nlinarith, fun e => n _ (right_ne_zero_of_mul e)⟩

theorem exhaust {p : (Z → ℝ) → Prop} (o : IsOpenProfile ψ) (hδ : 0 < δ) (hη : 0 < η) (zero : p 0)
    (more : ∀ χ α, ∀ u ∈ tsupport ψ, C.Elementary χ → C.Elementary α → χ ⊓ α = 0 → (∀ σ, α σ ≠ 0 → dist σ u ≤ δ) → p χ → p (χ ⊔ α)) :
    ∃ χ, C.Elementary χ ∧ p χ ∧ χ ≤ ψ ∧ mass ψ - η ≤ mass χ := by
  obtain ⟨s, m, cover⟩ := o.compact.elim_nhds_subcover (ball · δ) fun u _ => ball_mem_nhds u hδ
  suffices k : ∀ θ ψ', IsProfile θ → IsOpenProfile ψ' → θ ≤ ψ' → (∀ σ, θ σ ≠ 0 → ∃ u ∈ s, σ ∈ ball u δ) →
      ∃ χ, C.Elementary χ ∧ p χ ∧ χ ≤ ψ' ∧ mass θ - η ≤ mass χ from k ψ ψ o.profile o le_rfl fun σ n => by simpa using cover (subset_tsupport _ n)
  clear cover o
  induction s using Finset.cons_induction generalizing η with
  | empty => exact fun θ _ _ o _ z => ⟨0, .zero, zero, o.nonneg, by simp [show θ = 0 by simpa [funext_iff] using z, hη.le]⟩
  | cons u s _ ih =>
    intro θ ψ q o l z
    have cut {V} (v : IsOpen V) : IsOpenProfile (V.indicator ψ) := by
      obtain ⟨M, b⟩ := o.bdd
      have n := o.nonneg
      refine ⟨indicator_nonneg fun σ _ => n σ, ?_, ⟨M, forall_mem_range.2 fun σ => (indicator_le_self' (fun σ _ => n σ) σ).trans (b ⟨σ, rfl⟩)⟩,
        o.compact.mono (by simp)⟩
      convert o.lsc.inf (v.lowerSemicontinuous_indicator ((n 1).trans (b ⟨1, rfl⟩))) using 2 with σ
      by_cases e : σ ∈ V
      exacts [by simpa [e] using b ⟨σ, rfl⟩, by simpa [e] using n σ]
    have o₁ := cut (isOpen_ball (x := u) (ε := δ))
    obtain ⟨β, w, big, -⟩ := o₁.exists_within (half_pos hη)
    obtain ⟨α, e, w₁, w₂⟩ := C.exists_elementary w o₁
    have sub : tsupport α ⊆ ball u δ := fun σ h => mem_of_indicator_ne_zero ((e.isOpen.nonneg σ).trans_lt (w₂.lt σ h)).ne'
    have q₁ := q.indicator (measurableSet_ball (x := u) (ε := δ)); have q₂ := q.indicator (measurableSet_ball (x := u) (ε := δ)).compl
    obtain ⟨χ, e', pχ, le, big'⟩ := ih (half_pos hη) (fun v h => m v (by simp [h])) _ _ q₂ (cut (isClosed_tsupport α).isOpen_compl)
      ((indicator_mono l).trans (indicator_le_indicator_of_subset (compl_subset_compl.2 sub) o.nonneg)) fun σ n => by
        obtain ⟨n, n'⟩ := indicator_apply_ne_zero.1 n
        simpa only [Finset.mem_cons, exists_eq_or_imp, (mem_compl_iff ..).1 n, false_or] using z σ n'
    have self {V : Set Z} : V.indicator ψ ≤ ψ := indicator_le_self' fun σ _ => o.nonneg σ
    have d : χ ⊓ α = 0 := le_antisymm (fun σ => by
      by_cases h : σ ∈ tsupport α
      exacts [inf_le_of_left_le (by simpa [h] using le σ), inf_le_of_right_le (image_eq_zero_of_notMem_tsupport h).le])
      (le_inf e'.isOpen.nonneg e.isOpen.nonneg)
    refine ⟨χ ⊔ α, e'.sup e, more χ α u (m u (by simp)) e' e d (fun σ n => le_of_lt (sub (subset_tsupport _ n))) pχ,
      sup_le (le.trans self) ((w₂.le o₁).trans self), ?_⟩
    have h₁ := mass_sup_add_inf e'.isOpen.profile w₂.profile; have h₂ := mass_add q₁ q₂
    rw [d, mass_zero] at h₁; rw [indicator_self_add_compl] at h₂
    linarith [mass_mono w.profile w₂.profile (w₁.le e.isOpen), mass_mono q₁ o₁.profile (indicator_mono l)]

theorem layer_le (p : SmoothingHypothesisPrice K) {S' S N A : K.Sub Unit} (q : IsSubbundlePair S' S) (n : Bdl N) (i' : Indep S' A) (i : Indep S A) (b t : ℝ) :
    t * (rk (N ⊓ S) - rk (N ⊓ S')) ≤ ht (S' ⊔ N) - ht (S ⊔ N) + h1 S' S 0 + (rk S - rk S') * hp b A t + |b| * exc (N ⊓ S) (S' ⊔ A) := by
  have l := q.3
  have x : IsSubbundlePair S' (S' ⊔ N ⊓ S) := ⟨q.1, Bdl.sup q.1 (Bdl.inf n q.2), le_sup_left⟩
  have main := (le_h0 x x.2 x.3 le_rfl _).trans (p q i' i x.3 (by order) b 0 t)
  grw [excess_sup_le₂, excess_eq_zero₂.2 le_sup_left] at main
  have h₁ := ht_sup_add_inf (Bdl.sup q.1 n) q.2; have h₂ := rk_sup_add_inf S' (N ⊓ S)
  rw [sup_inf_assoc_of_le _ l, show S' ⊔ N ⊔ S = S ⊔ N by order] at h₁
  rw [show S' ⊓ (N ⊓ S) = N ⊓ S' by order] at h₂
  linear_combination main + h₁ - t * h₂ + h0_sub_h1 S' S 0

namespace Tame
variable (T : Tame φ F c)
include T

theorem elementary (e : C.Elementary χ) : ∃ M, ∀ w > 0, w ≤ F.width → ∀ᶠ h : ℝ in 𝓝[>] 0,
    Bdl (φ (F.K (h • χ) ⊓ F.T w)) ∧ ht (φ (F.K (h • χ) ⊓ F.T w)) ≤ M * w * h := by
  induction e with
  | zero =>
    refine ⟨0, fun w _ _ => ?_⟩
    have n := T.neutral (F.const_T w); simp [n.1, n.2]
  | @bump ψ s u k _ _ _ p =>
    refine ⟨c * s * Z.exp u / F.width, fun w hw l => ?_⟩
    filter_upwards [eventually_mul_le (c * s) hw, self_mem_nhdsWithin] with h le (q : 0 < h)
    have H := T.high k (mul_pos q p) (by linarith) l u
    have r : rk (φ (F.K ((h * s) • Z.shift u ψ) ⊓ F.T w)) ≤ w / F.width := by
      have := F.width_pos
      rw [φ.rk_eq (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))), le_div_iff₀' this]; grw [rk_mono inf_le_right, F.rk_T l, max_eq_left hw.le]
    have := T.pos; have := Z.exp_pos u; have e := H.ht_le
    rw [rk_bot, ht_bot] at e; rw [smul_smul]
    exact ⟨H.bundle_of_high, by linear_combination e + c * (h * s) * Z.exp u * r⟩
  | sup e e' ih ih' =>
    obtain ⟨M, k⟩ := ih; obtain ⟨M', k'⟩ := ih'
    refine ⟨M + M', fun w hw l => ?_⟩
    filter_upwards [k w hw l, k' w hw l, self_mem_nhdsWithin] with h k k' (q : 0 < h)
    rw [smul_sup_profile q, F.K_sup (e.isOpen.profile.smul q.le) (e'.isOpen.profile.smul q.le), inf_inf_distrib_right, φ.map_inf (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_)))]
    exact ⟨Bdl.inf k.1 k'.1, by linarith [ht_inf_le k.1 k'.1]⟩

theorem h1_le (e : C.Elementary χ) (e' : C.Elementary ψ) (le : χ ≤ ψ) (hw : 0 < w) (l : w ≤ F.width) (hη : 0 < η) : ∀ᶠ h : ℝ in 𝓝[>] 0,
    IsSubbundlePair (φ (F.K (h • ψ) ⊓ F.T w)) (φ (F.K (h • χ) ⊓ F.T w)) ∧ h1 (φ (F.K (h • ψ) ⊓ F.T w)) (φ (F.K (h • χ) ⊓ F.T w)) 0 ≤ η * h := by
  obtain ⟨M, k⟩ := T.elementary e; obtain ⟨M', k'⟩ := T.elementary e'
  obtain ⟨v, small, hv, vw⟩ := ((eventually_mul_le M hη).and (Ioc_mem_nhdsGT hw)).exists
  filter_upwards [k w hw l, k' w hw l, k v hv (vw.trans l), eventually_mul_le (mass ψ) hv, self_mem_nhdsWithin] with h k k' n m (q : 0 < h)
  have p := e.isOpen.profile.smul q.le; have p' := e'.isOpen.profile.smul q.le
  replace le := smul_le_smul_of_nonneg_left le q.le
  replace m : mass (h • ψ) ≤ v := by simpa [mul_comm] using m
  have m' := (mass_mono p p' le).trans m
  have sub := F.K_anti p p' le; have sub' := F.T_mono vw
  have s : IsSubbundlePair (φ (F.K (h • ψ) ⊓ F.T w)) (φ (F.K (h • χ) ⊓ F.T w)) := ⟨k'.1, k.1, φ.mono (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) (by order)⟩
  refine ⟨s, (h1_le_of_sup (isSubbundlePair_bot n.1) s bot_le ?_ 0).trans ((h1_le_ht (isSubbundlePair_bot n.1) le_rfl).trans (n.2.trans (by gcongr)))⟩
  rw [← φ.map_sup (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_)))]; congr 1
  refine F.eq_of_le (by order) ?_
  have r := congrArg (F.width * ·) (rk_sup_add_inf (F.K (h • χ) ⊓ F.T v) (F.K (h • ψ) ⊓ F.T w))
  rw [show F.K (h • χ) ⊓ F.T v ⊓ (F.K (h • ψ) ⊓ F.T w) = F.K (h • ψ) ⊓ F.T v by order] at r
  simp only [mul_add, F.rk_K_T, p, p', l, vw.trans l, max_eq_left, sub_nonneg, m, m', m.trans vw, m'.trans vw] at r ⊢; linarith

variable [C.Wide]

theorem exists_le_hp (P : SmoothingHypothesisPrice K) (e : C.Elementary ψ) (pos : 0 < mass ψ) : ∃ M ≥ 0, ∀ w > 0, 2 * w ≤ F.width → ∀ B, C.Alg B → On F.sitesᶜ B →
    High ⊥ B (-w) → ∀ b t, ∃ u ∈ tsupport ψ, t * rk B - M * w ≤ hp b (φ (C.tr u (B : L.Sub Unit))) t := by
  obtain ⟨M, hM⟩ := T.elementary e
  have W := F.width_pos
  refine ⟨2 * F.width * (2 * |M| + 3) / mass ψ + 1, by positivity, fun w hw l B a o H b t => by_contra fun n => ?_⟩
  push Not at n
  have hw' : 0 < 2 * w := by positivity
  obtain ⟨m, hm⟩ : ∃ m, m = 2 * (2 * |M| + 3) * w / mass ψ := ⟨_, rfl⟩
  obtain ⟨ε, hε, small⟩ := exists_pos_mul_lt (div_pos hw W) |b|
  obtain ⟨δ, hδ, val⟩ := F.values a o ε hε
  obtain ⟨χ, e', k, le, big⟩ := exhaust (C := C) (p := fun χ => ∀ η > 0, ∀ᶠ h : ℝ in 𝓝[>] 0,
    (m * mass χ - η) * h ≤ ht (φ (F.K (h • χ) ⊓ F.T (2 * w)) ⊔ φ (F.Γ B))) e.isOpen hδ (half_pos pos)
    (fun η hη => eventually_nhdsWithin_of_forall fun h (q : 0 < h) => le_trans (by simp; positivity)
      (ht_nonneg (Neutral.sup (T.neutral (by simpa using F.const_T _)) (T.neutral (F.const_Γ _))).1)) fun χ α u mem e e' d near ih η hη => by
    filter_upwards [ih _ (half_pos hη), T.h1_le e (e.sup e') le_sup_left hw' l (half_pos hη), eventually_thin e'.isOpen hδ near,
      eventually_mul_le (mass (χ ⊔ α)) hw, self_mem_nhdsWithin] with h ih ⟨s, one⟩ thin μ (q : 0 < h)
    have p := e.isOpen.profile.smul q.le; have p' := (e.sup e').isOpen.profile.smul q.le
    have add : mass (χ ⊔ α) = mass χ + mass α := by simpa [d] using mass_sup_add_inf e.isOpen.profile e'.isOpen.profile
    have μ' := mul_nonneg q.le (mass_nonneg e'.isOpen.profile)
    have a' := C.alg_tr u a; have o' := C.on_tr a o u
    have i χ : Indep (φ (F.K χ ⊓ F.T (2 * w))) (φ (C.tr u B)) := T.indep (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) a' F.indep
    have main := layer_le P s (T.neutral (F.const_Γ B)).1 (i _) (i _) b t
    have x : exc (F.Γ B ⊓ (F.K (h • χ) ⊓ F.T (2 * w))) (F.K (h • (χ ⊔ α)) ⊓ F.T (2 * w) ⊔ C.tr u B) ≤ ε * (h * mass α) := by
      have v := val _ (by simpa using thin.shift u⁻¹)
      rw [← (C.tr u).exc_apply_apply (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))), (C.tr u).map_sup (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) a, C.tr_const u (F.const_Γ B), F.tr_K (thin.shift _).profile,
        mass_shift, mass_smul, show Z.shift u (Z.shift u⁻¹ (h • α)) = h • α by ext; simp [shift]] at v
      rw [smul_sup_profile q, F.K_sup p thin.profile, inf_right_comm, inf_sup_indep F.indep F.indep]
      grw [excess_inf_le₂, excess_eq_zero₂.2 (le_sup_of_le_left inf_le_right), zero_add, ← v]; exact excess_mono₃ inf_le_left le_rfl
    have r χ (p : IsProfile χ) (μ : mass χ ≤ w) : rk (φ (F.K χ ⊓ F.T (2 * w))) = (2 * w - mass χ) / F.width ∧
        rk (φ (F.Γ B) ⊓ φ (F.K χ ⊓ F.T (2 * w))) = ((2 * w - mass χ) * rk B - ht B) / F.width := by
      rw [← φ.map_inf (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))), φ.rk_eq (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))), φ.rk_eq (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))), eq_div_iff W.ne', eq_div_iff W.ne', mul_comm _ F.width,
        mul_comm _ F.width, ← inf_assoc, F.rk_K_T p l, F.rk_Γ_K B p l, H.2.h0_eq H.1 (by linarith), ht_bot, rk_bot]
      exact ⟨max_eq_left (by linarith), by ring⟩
    rw [add] at μ
    have r₁ := r _ p (by rw [mass_smul]; linarith); have r₂ := r _ p' (by rw [mass_smul, add]; linarith)
    rw [r₁.1, r₁.2, r₂.1, r₂.2, ← φ.map_inf (X := F.Γ B) (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))), ← φ.map_sup (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) a', φ.exc_apply_apply (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_)))] at main
    grw [x] at main
    simp only [mass_smul, add] at main
    have n : m + w / F.width ≤ (t * rk B - hp b (φ (C.tr u B)) t) / F.width := by
      rw [le_div_iff₀ W, add_mul, div_mul_cancel₀ _ W.ne', hm]; linear_combination (n u mem).le
    linear_combination main + m * h * add + ih + one + mul_le_mul_of_nonneg_left (add_le_add n small.le) μ'
  obtain ⟨h, k, ⟨s, one⟩, ⟨-, top⟩, (q : 0 < h)⟩ := ((k w hw).and ((T.h1_le e' e le hw' l hw).and ((hM _ hw' l).and self_mem_nhdsWithin))).exists
  have h₁ := le_h1 s s.1 le_rfl s.3 0; have h₂ := ht_sup_neutral s.2 (T.neutral (F.const_Γ B))
  have h₃ : (2 * |M| + 3) * w ≤ m * mass χ := by
    rw [hm, div_mul_eq_mul_div, le_div_iff₀ pos]; linear_combination 2 * (2 * |M| + 3) * w * big
  nlinarith [mul_le_mul_of_nonneg_right (le_abs_self M) (mul_pos hw q).le, mul_pos hw q]

theorem exists_compact_height_image_le (P : SmoothingHypothesisPrice K) : ∃ U, IsCompact U ∧ ∃ M ≥ 0, ∀ᶠ w in 𝓝[>] 0, ∀ B : L.Sub Unit, C.Alg B → High ⊥ B (-w) →
    ∃ u ∈ U, Bdl (φ (C.tr u B)) ∧ ht (φ (C.tr u B)) ≤ M * w := by
  obtain ⟨ψ, k, p, cont, adj, pos, -⟩ := C.exists_bump one_pos
  have e := Square.Elementary.bump 1 k p cont adj one_pos
  obtain ⟨M, M0, main⟩ := T.exists_le_hp P e (by simpa using mass_pos p cont pos)
  refine ⟨_, e.isOpen.compact, M, M0, ?_⟩
  filter_upwards [eventually_mul_le 2 F.width_pos, self_mem_nhdsWithin] with w l hw B a H
  wlog o : On F.sitesᶜ B generalizing B
  · obtain ⟨g, o⟩ := exists_on_compl F.countable B
    obtain ⟨u, m, b, h⟩ := this _ (C.copious_alg.perm g a) (by simpa using H.perm g) o
    rw [C.tr_perm u g a, T.map_perm g (C.alg_tr u a)] at b h
    rw [subbundle_perm_iff] at b; exact ⟨u, m, b, ht_perm g b ▸ h⟩
  choose u m k using fun n : ℕ => main w hw l B a o H (2 * n) n
  let X (n : ℕ) := smoothing (2 * n) (φ (C.tr (u n) B)) n
  have b n : Bdl (X n) := subbundle_smoothing ..
  replace k n : ht (X n) + dist (φ (C.tr (u n) B)) (X n) * n ≤ M * w := by
    have := k n
    rw [hp_eq, abs_of_nonneg (by positivity)] at this
    rw [dist_comm, dist_eq_two_mul_excess, φ.rk_eq (C.alg_tr _ a), (C.tr _).rk_eq a]; linarith
  obtain ⟨z, mem, j, mono, lim⟩ := e.isOpen.compact.tendsto_subseq m
  refine ⟨z, mem, bdl_and_height_le_of_tendsto (Z := X ∘ j) ((((φ.continuous (C.alg_tr · a) (C.continuous_tr a)).tendsto z).comp lim).congr_dist ?_)
    tendsto_const_nhds (.of_forall fun n => ⟨b _, (le_add_of_nonneg_right (by positivity)).trans (k _)⟩)⟩
  refine (squeeze_zero' (f := fun n => dist (φ (C.tr (u n) B)) (X n)) (by simp) ((eventually_gt_atTop 0).mono fun n p => ?_)
    (tendsto_const_div_atTop_nhds_zero_nat (M * w))).comp mono.tendsto_atTop
  rw [le_div_iff₀ (by positivity)]; linarith [k n, ht_nonneg (b n)]

end Tame
end GaussianFoundations.Rigid
end
end

-- CodesAndCurves/Rigidity/Jets.lean
section
noncomputable section
namespace GaussianFoundations.Rigid
open Rules Filter Topology Set GaussianFoundations.Flow
variable {L K : Lin} [World L] [World K] {Z : Flow} {C : Square L Z} [C.Wide] {φ : PartialRankEmbedding C.Alg K} {F : GaussianFoundations.Rules.Factor C} {B : L.Sub Unit} {U : Set Z}
  {c t w δ η : ℝ}

theorem near_jets (a : C.Alg B) (o : On F.sitesᶜ B) (H : High ⊥ B (-w)) (l : w < F.width) (hη : 0 < η) : ∃ δ > 0, ∀ α, Thin δ 1 α →
    mass α = F.width * (1 - rk (F.K α)) ∧ dist (F.Γ B ⊔ F.K α) (B ⊔ F.K α) ≤ η * (1 - rk (F.K α)) := by
  have W := F.width_pos
  obtain ⟨δ, hδ, val⟩ := F.values a o (η / F.width / 2) (by positivity)
  obtain ⟨δ', hδ', μ⟩ := Thin.mass_le Z (lt_min W (sub_pos.2 l))
  refine ⟨min δ δ', by positivity, fun α thin => ?_⟩
  replace val := val α (thin.mono (min_le_left ..)); replace μ := le_min_iff.1 (μ 1 α (thin.mono (min_le_right ..)))
  have e : mass α = F.width * (1 - rk (F.K α)) := by rw [mul_sub, F.rk_K thin.profile, max_eq_left (by linarith)]; ring
  have r := F.rk_Γ_K B thin.profile le_rfl; have r' := F.rk_Γ B
  rw [H.2.h0_eq H.1 (by linarith)] at r r'; rw [F.T_width, inf_top_eq] at r
  have same : rk (F.Γ B ⊔ F.K α) = rk (B ⊔ F.K α) := mul_left_cancel₀ W.ne' <| by
    rw [(F.indep' (A := B) (B := F.K α)).rk_sup]; rw [rk_bot] at r r'
    linear_combination F.width * rk_sup_add_inf (F.Γ B) (F.K α) - r + r' + rk B * e
  refine ⟨e, ?_⟩
  rw [sup_comm] at val
  grw [dist_eq_two_mul_excess, same, excess_sup_le₂, val, excess_eq_zero₂.2 le_sup_right, e]; apply le_of_eq; field_simp; ring

def Light (φ : PartialRankEmbedding C.Alg K) (U : Set Z) (t : ℝ) : Prop :=
  ∀ᶠ w in 𝓝[>] 0, ∀ B : L.Sub Unit, C.Alg B → High ⊥ B (-w) → ∃ u ∈ U, Bdl (φ (C.tr u B)) ∧ ht (φ (C.tr u B)) ≤ t * w

namespace Tame
variable (T : Tame φ F c)
include T

theorem exists_thin (k : IsCompact U) (t0 : 0 ≤ t) (H : Light φ U t) (hδ : 0 < δ) (hη : 0 < η) :
    ∃ α, Thin δ 1 α ∧ 0 < mass α ∧ ∃ u ∈ U, Bdl (φ (C.tr u (F.K α))) ∧ ht (φ (C.tr u (F.K α))) ≤ (t + η) * mass α := by
  obtain ⟨ψ, bump, p, cont, adj, pos, near⟩ := C.exists_bump hδ
  obtain ⟨θ, hθ, small⟩ := exists_pos_mul_lt hη (t + 1)
  obtain ⟨E, E0, hE⟩ := (k.bddAbove_image Z.continuous_exp.continuousOn).exists_ge 0
  have o := IsOpenProfile.of_continuous p cont; have W := F.width_pos; have c0 := T.pos
  replace pos := mass_pos p cont pos
  obtain ⟨r, (hr : 0 < r), H⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 H
  obtain ⟨h, thin, wide, shallow, rare, (q : 0 < h)⟩ := ((eventually_thin o hδ near).and <| (eventually_mul_le c W).and <|
    (eventually_mul_le ((1 + θ) * mass ψ) hr).and <|
    (eventually_mul_le (c * E * (C.genus + mass ψ ^ 2)) (by positivity : 0 < F.width * (θ * mass ψ) ^ 2)).and self_mem_nhdsWithin).exists
  have ⟨b, up⟩ := F.ht_bump bump q W.le le_rfl 1
  simp only [F.T_width, inf_top_eq, show Z.shift 1 ψ = ψ by ext; simp [shift], Z.exp_one] at b up
  have s := isSubbundlePair_bot b; have a := C.alg_step C.Alg.bot (F.alg_K _) s (-((1 + θ) * mass ψ * h))
  obtain ⟨u, m, b', up'⟩ := H ⟨by positivity, shallow⟩ _ a (.step s _)
  have le := step_le s (-((1 + θ) * mass ψ * h))
  have h₁ := F.comass_mul_le (o.smul q.le) (bundle_step s _) le; have h₂ := ht_step_le_right s (-((1 + θ) * mass ψ * h))
  generalize step ⊥ (F.K (h • ψ)) _ = X at *
  rw [comass_smul, ← mass_adj, adj] at h₁
  have h₃ : F.width - h * mass ψ ≤ F.width * rk (F.K (h • ψ)) := by simp [F.rk_K thin.profile]
  have h₄ : F.width * (θ * mass ψ) * (rk (F.K (h • ψ)) - rk X) ≤ (C.genus + mass ψ ^ 2) * h :=
    le_of_mul_le_mul_left (by linear_combination F.width * (h₁ + h₂) + up + h * mass ψ * h₃) q
  have h₅ : c * Z.exp u * (rk (F.K (h • ψ)) - rk X) ≤ θ * mass ψ := by
    have := sub_nonneg.2 (rk_mono le)
    grw [hE _ ⟨u, m, rfl⟩]
    exact le_of_mul_le_mul_left (a := F.width * (θ * mass ψ)) (by linear_combination c * E * h₄ + rare) (by positivity)
  have high := T.high bump q wide le_rfl u
  rw [F.T_width, inf_top_eq, show h • Z.shift u ψ = Z.shift u (h • ψ) from rfl, ← F.tr_K thin.profile] at high
  have a' := C.alg_tr u a; have aK := C.alg_tr u (F.alg_K (h • ψ))
  have h₆ := slopesGe_zero.1 high.2 _ b' bot_le (φ.mono a' aK ((C.tr u).mono a (F.alg_K _) le))
  rw [φ.rk_eq a', φ.rk_eq aK, (C.tr u).rk_eq a, (C.tr u).rk_eq (F.alg_K _)] at h₆
  refine ⟨_, thin, by rw [mass_smul]; positivity, u, m, high.bundle_of_high, ?_⟩
  rw [mass_smul]; linear_combination h₆ + up' + h * h₅ + h * mass ψ * small.le

theorem exists_high (P : SmoothingHypothesisPrice K) (k : IsCompact U) (t0 : 0 ≤ t) (H : Light φ U t) :
    ∃ u ∈ U, ∀ w < F.width, ∀ B : L.Sub Unit, C.Alg B → High ⊥ B (-w) → High ⊥ (φ (C.tr u B)) (-(t * F.width)) := by
  have W := F.width_pos
  choose α thin pos u m b up using fun n : ℕ => T.exists_thin k t0 H (Nat.one_div_pos_of_nat (n := n)) (Nat.one_div_pos_of_nat (n := n))
  obtain ⟨z, mem, j, mono, lim⟩ := k.tendsto_subseq m
  refine ⟨z, mem, fun w l B a H => ?_⟩
  wlog o : On F.sitesᶜ B generalizing B
  · obtain ⟨g, o⟩ := exists_on_compl F.countable B
    simpa [C.tr_perm z g a, T.map_perm g (C.alg_tr z a)] using (this _ (C.copious_alg.perm g a) (by simpa using H.perm g) o).perm g⁻¹
  refine high_of_jets P (by positivity) fun η hη => ?_
  obtain ⟨δ, hδ, near⟩ := near_jets a o H l (half_pos hη)
  obtain ⟨n, small, close⟩ := ((((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp mono.tendsto_atTop).eventually_le_const
    (lt_min hδ (div_pos hη W))).and (Metric.tendsto_nhds.1 (((C.continuous_tr a).tendsto z).comp lim) _ (half_pos hη))).exists
  simp only [Function.comp, le_min_iff] at small close
  generalize j n = n at *
  obtain ⟨e, near⟩ := near _ ((thin n).mono small.1)
  have aK := F.alg_K (α n); have oK := C.on_tr aK (F.on_K _) (u n)
  have i u' := On.indep_compl oK (C.on_tr a o u')
  refine ⟨φ (C.tr (u n) (F.K (α n))), _, T.indep (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) (i z), b n, T.neutral (F.const_Γ B), ?_⟩
  rw [φ.rk_eq (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))), (C.tr _).rk_eq aK, ← φ.map_sup (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))), ← φ.map_sup (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))),
    φ.dist_eq (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_)))]
  have r : 0 < 1 - rk (F.K (α n)) := pos_of_mul_pos_right (e ▸ pos n) W.le
  refine ⟨sub_pos.1 r, by grw [up, e, small.2]; apply le_of_eq; field_simp, ?_⟩
  rw [← (C.tr (u n)).dist_eq (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))), (C.tr _).map_sup (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) aK, (C.tr _).map_sup a aK, C.tr_const _ (F.const_Γ B)] at near
  have d := dist_sup_pow (i (u n)).symm (i z).symm
  rw [Lin.Sub.pow_unit, (C.tr _).rk_eq aK] at d
  grw [dist_triangle _ (C.tr (u n) B ⊔ C.tr (u n) (F.K (α n))), near, d, close]; linarith

end Tame

theorem High.tr (H : High ⊥ B (-w)) (a : C.Alg B) (u : Z) : High ⊥ (C.tr u B) (-(Z.exp u * w)) := by
  obtain ⟨b, e⟩ := C.ht_tr a H.bundle_of_high u
  refine ⟨isSubbundlePair_bot b, (slopesGe_iff (isSubbundlePair_bot b)).2 ?_⟩
  have := h0_sub_h1 ⊥ (C.tr u B) (Z.exp u * w)
  rw [C.h0_tr a, e, (C.tr u).rk_eq a, H.2.h0_eq H.1 (by simp), ht_bot] at this
  rw [neg_neg]; linarith

theorem exists_ratio (P : SmoothingHypothesisPrice K) (H : ∀ w, ∃ F : GaussianFoundations.Rules.Factor C, w ≤ F.width ∧ ∃ c, Tame φ F c) : ∃ d, Ratio φ d := by
  obtain ⟨F, -, c, T⟩ := H 0
  let S := {d | ∃ w > 0, Bounds φ w (d * w)}
  have S0 : ∀ d ∈ S, 0 ≤ d := fun d ⟨w, p, h⟩ => nonneg_of_mul_nonneg_left (h.nonneg p.le) p
  have mem {w t} (p : 0 < w) (h : Bounds φ w t) : t / w ∈ S := ⟨w, p, by rwa [div_mul_cancel₀ _ p.ne']⟩
  have ne : S.Nonempty := by
    obtain ⟨U, k, M, M0, h⟩ := T.exists_compact_height_image_le P
    obtain ⟨u, -, h⟩ := T.exists_high P k M0 h
    obtain ⟨w, p, l⟩ := exists_pos_mul_lt F.width_pos (Z.exp u⁻¹)
    exact ⟨_, mem (t := M * F.width) p fun B a b => by simpa only [C.tr_tr _ _ a, inv_mul_cancel, C.tr_one a] using h _ l _ (C.alg_tr _ a) (b.tr a u⁻¹)⟩
  refine ⟨sInf S, T.1, fun {w t} p => ⟨fun h => (le_div_iff₀ p).1 (csInf_le ⟨0, S0⟩ (mem p h)), fun l => .mono ?_ le_rfl l⟩⟩
  refine .of_tendsto (l := 𝓝[>] sInf S) ((tendsto_id.mono_left nhdsWithin_le_nhds).mul_const w)
    (eventually_nhdsWithin_of_forall (a := sInf S) (s := Ioi (sInf S)) fun d (l : sInf S < d) => ?_).frequently
  obtain ⟨d', m, l⟩ := exists_lt_of_csInf_lt ne l
  have light : Light φ {1} d := by
    obtain ⟨v, hv, h⟩ := m
    filter_upwards [Ioo_mem_nhdsGT hv, eventually_mul_le d (mul_pos (sub_pos.2 l) hv)] with ε ⟨p, lt⟩ small B a b
    have k := (h.shrink T.1 p lt).mono le_rfl (mul_le_mul_of_nonneg_right (b := d' * v / (v - ε)) (c := d)
      ((div_le_iff₀ (sub_pos.2 lt)).2 (by linarith)) p.le)
    have := (k a b).ht_le
    rw [rk_bot, ht_bot] at this
    exact ⟨1, rfl, by rw [C.tr_one a]; exact ⟨(k a b).bundle_of_high, by nlinarith [k.nonneg p.le, rk_le_one (φ B)]⟩⟩
  have lim : Tendsto (fun v : ℝ => (d + d * (1 + w) / v) * w) atTop (𝓝 (d * w)) := by
    simpa using (((tendsto_const_nhds (x := d * (1 + w))).div_atTop tendsto_id).const_add d).mul_const w
  refine .of_tendsto lim (frequently_atTop.2 fun v => ?_)
  obtain ⟨F, wide, c, T⟩ := H (|v| + 2 + w)
  obtain ⟨_, rfl, h⟩ := T.exists_high P isCompact_singleton ((S0 _ m).trans l.le) light
  have k : Bounds φ (F.width - 1) (d * F.width) := fun B a b => C.tr_one a ▸ h _ (by simp) B a b
  have q : 0 < F.width - 1 - w := by linarith [abs_nonneg v]
  exact ⟨F.width - 1 - w, by linarith [le_abs_self v], (k.shrink T.1 p (sub_pos.1 q)).mono le_rfl (le_of_eq (by field_simp; ring))⟩

end GaussianFoundations.Rigid
end
end

-- CodesAndCurves/Rigidity/AnyConstant.lean
section
noncomputable section
namespace GaussianFoundations.Rigid
open Lin.Sub Rules Filter Topology MeasureTheory
variable {L K : Lin} [World L] [World K] {ι : Type} [Finite ι] {P : Class L} {Φ : L.Sub (ι ⊕ Unit)} {Y Y' : L.Sub ι} {d : ℝ}

theorem map_pack (φ : PartialRankEmbedding P K) (m : P Φ) (y : P Y) : φ (pack Φ Y) = pack (φ Φ) (φ Y) := by
  rw [pack, pack, φ.map_map _ (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))), φ.map_inf m (P.comap y), φ.map_comap _ y]

theorem isPacking_map (φ : PartialRankEmbedding P K) (m : P Φ) (p : IsPacking Φ) : IsPacking (φ Φ) := by
  have k {κ : Type} [Finite κ] (f : Mat _ κ) (e : Φ ⊓ ker f = ⊥) : φ Φ ⊓ ker f = ⊥ := by
    simpa [φ.map_inf m (P.comap P.bot), φ.map_comap _ P.bot] using congrArg (φ ·) e
  exact ⟨⟨_, by rw [← φ.map_map _ m, p.packs.map_fst, φ.map_pow (P.packBase m)]⟩, by rw [← φ.map_map _ m, p.target, φ.map_top], k _ p.3, k _ p.4⟩

theorem bundle_of_bundle_pack (p : IsPacking Φ) (b : Bdl Φ) (i : Indep Y Φ) (h : Bdl (pack Φ Y)) : Bdl Y := by
  have k := Bdl.pack (Bdl.packAlong (κ := ι) b) (Bdl.left (κ := ι) (Bdl.unpack b h))
  rwa [p.packs.unpack_pack, show (Y ⊓ (packBase Φ).pow ι).left ι = Y.left ι ⊓ (packBase Φ).pow _ by apply GaussianFoundations.Lin.Sub.ext; intro; aesop, (p.along ι).pack_inf_base,
    p.pack_left i] at k

theorem exists_packing (h : P.Ample) (ι : Type) [Finite ι] [Nonempty ι] {κ : Type} [Finite κ] (Y : L.Sub κ) :
    ∃ Φ : L.Sub (ι ⊕ Unit), IsPacking Φ ∧ P Φ ∧ Indep Y Φ :=
  have ⟨_, c, o⟩ := exists_on Y
  have ⟨Φ, p, m, o'⟩ := h.exists_packing ι c
  ⟨Φ, p, m, _, o, o'⟩

structure Scales (φ : PartialRankEmbedding P K) (d : ℝ) : Prop where
  nonneg : 0 ≤ d
  copious : P.IsCopyClosedClass
  map_perm {ι : Type} [Finite ι] (g) {Y : L.Sub ι} : P Y → φ (perm g Y) = perm g (φ Y)
  bdl {ι : Type} [Finite ι] {Y : L.Sub ι} : P Y → Bdl Y → Bdl (φ Y)
  ht_eq {ι : Type} [Finite ι] {Y : L.Sub ι} : P Y → Bdl Y → ht (φ Y) = d * ht Y
  h0_eq {ι : Type} [Finite ι] {Y' Y : L.Sub ι} : P Y' → P Y → IsSubbundlePair Y' Y → ∀ t, h0 (φ Y') (φ Y) (d * t) = d * h0 Y' Y t

theorem Ratio.scales {Z : Flow} {C : Square L Z} [C.Wide] {φ : PartialRankEmbedding C.Alg K} (R : Ratio φ d) : Scales φ d := by
  suffices k : ∀ {ι : Type} [Finite ι] {Y' Y : L.Sub ι}, C.Alg Y' → C.Alg Y → IsSubbundlePair Y' Y →
      Bdl (φ Y) ∧ ht (φ Y) = d * ht Y ∧ ∀ t, h0 (φ Y') (φ Y) (d * t) = d * h0 Y' Y t from
    ⟨R.nonneg, C.copious_alg, R.map_perm, fun y b => (k y y ⟨b, b, le_rfl⟩).1, fun y b => (k y y ⟨b, b, le_rfl⟩).2.1, fun y' y h => (k y' y h).2.2⟩
  intro ι _ Y' Y y' y h
  cases isEmpty_or_nonempty ι
  · have e (Y : L.Sub ι) : Y = ⊥ := le_bot_iff.1 fun x _ => Subsingleton.elim x 0
    rw [e Y, e Y']; simp
  obtain ⟨Φ, p, c, i⟩ := exists_packing C.ample ι (Y'.prod Y)
  obtain ⟨i', i⟩ := i.of_prod
  have a := C.const_alg c; have n := C.const_neutral c; have n' := R.neutral c; have q := isPacking_map φ a p
  have j' := R.indep y' a i'; have j := R.indep y a i
  have s : IsSubbundlePair (pack Φ Y') (pack Φ Y) := ⟨Bdl.pack n.1 h.1, Bdl.pack n.1 h.2, pack_mono h.3⟩
  have k := R.isSubbundlePair_image_of_algebraic (C.Alg.pack a y') (C.Alg.pack a y) s; have e := R.ht_eq (C.Alg.pack a y) s.2
  have e' := R.h0_eq (C.Alg.pack a y') (C.Alg.pack a y) s
  simp only [map_pack φ a, y, y'] at k e e'
  replace k : IsSubbundlePair (φ Y') (φ Y) := ⟨bundle_of_bundle_pack q n'.1 j' k.1, bundle_of_bundle_pack q n'.1 j k.2, φ.mono y' y h.3⟩
  have z : (Nat.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  rw [q.ht_pack n' k.2, p.ht_pack n h.2, mul_div_assoc', div_left_inj' z] at e
  exact ⟨k.2, e, fun t => by have e := e' t; rwa [q.h0_pack n' k, p.h0_pack n h, mul_div_assoc', div_left_inj' z] at e⟩

namespace Scales
variable {φ : PartialRankEmbedding P K} (S : Scales φ d) (y' : P Y') (y : P Y) (h : IsSubbundlePair Y' Y)
include S y' y h

theorem isSubbundlePair_image : IsSubbundlePair (φ Y') (φ Y) := ⟨S.bdl y' h.1, S.bdl y h.2, φ.mono y' y h.3⟩

theorem slopes_eq : slopes (φ Y') (φ Y) = (slopes Y' Y).map (d * ·) := by
  have q := S.isSubbundlePair_image y' y h
  refine GaussianFoundations.slopes_eq q ((integrable_map_measure (by fun_prop) (by fun_prop)).2 ((integrable_slopes h).const_mul d)) fun w => ?_
  rw [integral_map (by fun_prop) (by fun_prop)]
  obtain rfl | n := eq_or_ne d 0
  · rw [h0_neutral ⟨q.1, by simpa using S.ht_eq y' h.1⟩ ⟨q.2, by simpa using S.ht_eq y h.2⟩ q.3, φ.rk_eq y, φ.rk_eq y', mul_comm]
    simp [slopes_univ h]
  rw [← mul_div_cancel₀ w n, S.h0_eq y' y h, h0_eq_integral h, ← integral_const_mul]
  simp only [mul_max_of_nonneg _ _ S.nonneg, mul_add, mul_zero]

theorem step_eq (steps : P.HasSteps) (p : 0 < d) (a : ℝ) : step (φ Y') (φ Y) (d * a) = φ (step Y' Y a) := by
  have q := S.isSubbundlePair_image y' y h; have s := steps h y' y
  refine le_antisymm (ge_of_tendsto ((φ.tendsto_iff (.of_forall s) (s a)).2 ((tendsto_step h a).mono_left (nhdsWithin_mono a Set.Iio_subset_Iic_self)))
    (eventually_nhdsWithin_of_forall fun b (l : b < a) => ?_)) ?_
  · have k := S.isSubbundlePair_image (s b) y (subquotient_step_right h b)
    refine (step_mono q k (φ.mono y' (s b) (le_step h b)) le_rfl _).trans (step_eq_left k ((slopesLe_iff k).2 ?_) (mul_lt_mul_of_pos_left l p)).le
    rw [← mul_neg, S.h0_eq (s b) y (subquotient_step_right h b), (slopesLe_step h b).h0_eq (subquotient_step_right h b) (by simp), mul_zero]
  · refine le_step_of_max q (S.bdl (s a) (bundle_step h a)) (φ.mono y' (s a) (le_step h a)) (φ.mono (s a) y (step_le h a)) ?_
    rw [← mul_neg, S.h0_eq y' y h, h0_step h, S.ht_eq y' h.1, S.ht_eq (s a) (bundle_step h a), φ.rk_eq y', φ.rk_eq (s a)]; linarith

end Scales
end GaussianFoundations.Rigid
end
end

-- Zeros/ExplicitFormula/Main.lean
section
noncomputable section
namespace GaussianFoundations.Zeros
open Formula

instance [Riemann] : EnergyFormula where
  out {Z 𝓔 κ} h l := by
    classical
    obtain ⟨J⟩ := exists_weights h
    have o := J.j_one l
    let m (χ t) := if h : χ ∈ Irr Z then J.m ⟨χ, t, h⟩ else 0
    have irr {χ t} (n : m χ t ≠ 0) : χ ∈ Irr Z := by_contra fun h => n (by simp [m, h])
    have e {χ} (h : χ ∈ Irr Z) (t) : m χ t = J.m ⟨χ, t, h⟩ := by simp [m, h]
    have sum {A x} : HasSum (fun π : (Z → ℂ) × ℝ => m π.1 π.2 * normSq π.1 π.2 A) x ↔ HasSum (fun π => J.m π * π.sq A) x := by
      rw [← Function.Injective.hasSum_iff (g := fun π : Mode Z => (π.χ, π.t)) (fun _ _ => by simp [Mode.ext_iff])
        fun π => Not.imp_symm fun n => ⟨⟨π.1, π.2, irr (left_ne_zero_of_mul n)⟩, rfl⟩]
      simp only [Function.comp_def, e (Mode.irr _)]
    refine ⟨⟨m, irr, fun n => e (irr n) _ ▸ J.one_le o (e (irr n) _ ▸ n), fun χ t => ?_, fun χ => ?_, fun t => ?_⟩, fun a => sum.2 ?_, fun a s => ?_⟩
    · by_cases h : χ ∈ Irr Z
      · rw [e h, e (Irr.star h)]; exact J.m_bar ⟨χ, t, h⟩
      · simp [m, h, show star χ ∉ Irr Z from fun k => h (by simpa using Irr.star k)]
    · by_cases h : χ ∈ Irr Z
      · simpa only [e h] using J.sparse l h
      · simp [m, h]
    · exact (e one_mem_irr t).trans (congrArg Complex.re (J.j_plain l t))
    · have s := J.summable o a
      have p := J.term_nonneg o (𝓔.profile a).isBdd
      exact s.hasSum_iff.2 (le_antisymm (s.tsum_le_of_sum_le fun S => (div_le_iff₀' two_pos).1 (J.Q_le o a S)) ((le_div_iff₀' two_pos).1
        (J.energy_le o (𝓔.profile a) fun S => div_le_div_of_nonneg_right (s.sum_le_tsum S fun π _ => p π) zero_le_two).2))
    · exact (J.energy_le o a fun S => div_le_div_of_nonneg_right (sum_le_hasSum S (fun π _ => J.term_nonneg o a.isBdd π) (sum.1 s.hasSum)) zero_le_two).1

end GaussianFoundations.Zeros
end
end

