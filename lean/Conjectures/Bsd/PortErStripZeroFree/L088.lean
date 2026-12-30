import Conjectures.Bsd.PortErStripZeroFree.L058
import Conjectures.Bsd.PortErStripZeroFree.L076
import Conjectures.Bsd.PortErStripZeroFree.L083

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- Zeros/Crossings/TwistInvariance.lean
section
noncomputable section
namespace GaussianFoundations.Cross
open Filter Topology Rules Square Sheaf
variable {L : Lin} [World L] [Sheaves L] {Z : Flow} {C : Square L Z} {I : L.Sheaf Unit} {w w' η : ℝ} {S : Set Site} {A A' B₁ B₂ B' P φ ψ : Z → ℝ}
  {F F' H : GaussianFoundations.Rules.Factor C}

theorem Sec.rk {N : GaussianFoundations.Rules.Factor C → L.Sub Unit} (h : Sec I N) : Tendsto (fun F => rk (N F)) (wide C) (𝓝 (rk (sat I))) := by
  simpa [(Factor.width_pos _).ne'] using (h.height.div_atTop tendsto_width).const_sub (RankLattice.rk (sat I))

theorem exists_shift_disjoint (p : IsProfile φ) (q : IsProfile ψ) : ∃ u, ψ ⊓ Z.shift u φ = 0 := by
  obtain ⟨a, ha⟩ := (IsCompact.image q.compact Z.continuous_pos).bddAbove
  obtain ⟨b, hb⟩ := (IsCompact.image p.compact Z.continuous_pos).bddBelow
  refine ⟨Z.real (a - b + 1), funext fun z => le_antisymm (not_lt.1 fun h => ?_) ((q.inf (p.shift _)).nonneg z)⟩
  obtain ⟨h, h'⟩ := lt_min_iff.1 h
  have := ha ⟨z, subset_tsupport ψ h.ne', rfl⟩; have h := hb ⟨_, subset_tsupport φ h'.ne', rfl⟩
  simp at h; linarith

theorem tendsto_jets {N : GaussianFoundations.Rules.Factor C → L.Sub Unit} {d} (c : ∀ G, C.Const (N G)) (t : Tendsto (fun G => G.width * (1 - rk (N G))) (wide C) (𝓝 d))
    (p : IsProfile φ) : Tendsto (fun G => G.width * (1 - rk (G.K φ ⊔ N G))) (wide C) (𝓝 0) := by
  have key (G : GaussianFoundations.Rules.Factor C) (n : ℕ) (l : n * mass φ ≤ G.width) :
      ∃ ψ, IsProfile ψ ∧ mass ψ ≤ n * mass φ ∧ n * (1 - rk (G.K φ ⊔ N G)) ≤ 1 - rk (G.K ψ ⊔ N G) := by
    induction n with
    | zero => exact ⟨0, .zero, by simp⟩
    | succ n ih =>
      push_cast at l ⊢
      obtain ⟨ψ, q, m, h⟩ := ih (by linarith [mass_nonneg p])
      obtain ⟨u, z⟩ := exists_shift_disjoint p q
      have e := mass_sup_add_inf q (p.shift u); rw [z, mass_zero, mass_shift] at e
      refine ⟨_, q.sup (p.shift u), by linarith, ?_⟩
      have r := (C.tr u).rk_eq (Class.sup _ (G.alg_K φ) (C.const_alg (c G)))
      rw [(C.tr u).map_sup (G.alg_K φ) (C.const_alg (c G)), G.tr_K p, C.tr_const u (c G)] at r
      have s := rk_sup_add_inf (G.K ψ ⊔ N G) (G.K (Z.shift u φ) ⊔ N G)
      rw [← sup_sup_distrib_right, ← G.K_inf q (p.shift u) (by linarith), z] at s; simp at s
      rw [G.K_sup q (p.shift u)]
      linarith [rk_mono (le_inf (sup_le_sup_right (inf_le_left (a := G.K ψ) (b := G.K (Z.shift u φ))) (N G)) (sup_le_sup_right inf_le_right _))]
  refine tendsto_order.2 ⟨fun a h => .of_forall fun G => h.trans_le (mul_nonneg G.width_pos.le (sub_nonneg.2 (rk_le_one _))), fun ε q => ?_⟩
  obtain ⟨n, h⟩ := exists_lt_nsmul q d
  filter_upwards [wide_gt (n * mass φ), t.eventually (gt_mem_nhds h)] with G l h
  obtain ⟨ψ, -, -, k⟩ := key G n l.le
  grw [← rk_mono (le_sup_right (a := G.K ψ))] at k
  exact lt_of_mul_lt_mul_left (a := (n : ℝ)) (by rw [nsmul_eq_mul] at h; linarith [mul_le_mul_of_nonneg_left k G.width_pos.le]) n.cast_nonneg

theorem sup_inf_layer {X T Q : L.Sub Unit} (i : Indep X Q) (j : Indep T Q) : (X ⊔ Q) ⊓ T = X ⊓ T ⊔ Q ⊓ T := by
  rw [← sup_inf_assoc_of_le Q inf_le_right, inf_sup_indep i j, inf_assoc, inf_eq_right.2 (le_sup_left (a := T))]

theorem compare {D X₁ X₂ Y₁ Y₂ U V : L.Sub Unit} (top : sat I = ⊤) (i : Lies S I) (d : (Bdl ⊓ On Sᶜ) D) (x₁ : (Bdl ⊓ On Sᶜ) X₁) (x₂ : (Bdl ⊓ On Sᶜ) X₂)
    (y₁ : (Bdl ⊓ On Sᶜ) Y₁) (y₂ : (Bdl ⊓ On Sᶜ) Y₂) (u : Bdl U) (v : Bdl V) (u₁ : X₁ ≤ U) (u₂ : X₂ ≤ U) (v₁ : Y₁ ≤ V) (v₂ : Y₂ ≤ V) :
    Sheaf.len (sheaf X₁ ⊔ sheaf X₂) I ≤ Sheaf.len (sheaf Y₁ ⊔ sheaf Y₂) I + (Sheaf.len (sheaf U) I - Sheaf.len (sheaf U) (sheaf D ⊔ I)) +
      2 * (Sheaf.len (sheaf V) I - Sheaf.len (sheaf V) (sheaf D ⊔ I)) + height I * ((exc (X₁ ⊔ Y₁) D - rk Y₁) + (exc (X₂ ⊔ Y₂) D - rk Y₂)) := by
  have s {J K : L.Sheaf Unit} (l : I ≤ K) : sat J ≤ sat K := (le_top.trans top.ge).trans (Lax.mono _ l)
  have e J : Sheaf.len J I - Sheaf.len J (sheaf D ⊔ I) = Sheaf.len (J ⊓ (sheaf D ⊔ I)) I := by
    have := len_inf_eq J (sheaf D ⊔ I) I; rw [inf_eq_right.2 le_sup_right] at this; linarith
  have mono {J K} (l : J ≤ K) : Sheaf.len J I - Sheaf.len J (sheaf D ⊔ I) ≤ Sheaf.len K I - Sheaf.len K (sheaf D ⊔ I) := by
    rw [e, e]; exact len_mono (inf_le_inf_right _ l) le_rfl (s le_rfl)
  have near {X Y : L.Sub Unit} (x : (Bdl ⊓ On Sᶜ) X) (y : (Bdl ⊓ On Sᶜ) Y) (l : Y ≤ V) (l' : sheaf Y ≤ sheaf Y₁ ⊔ sheaf Y₂) :
      Sheaf.len (sheaf X) (sheaf Y₁ ⊔ sheaf Y₂ ⊔ (sheaf D ⊔ I)) ≤
        Sheaf.len (sheaf V) I - Sheaf.len (sheaf V) (sheaf D ⊔ I) + height I * (exc (X ⊔ Y) D - rk Y) := by
    have b := Class.sup _ (Class.sup _ x y) d
    have := len_mono (F := sheaf X ⊔ sheaf Y ⊔ sheaf D) (le_sheaf b.1 (by simp only [Hom.map_sup]; gcongr <;> exact sat_sheaf_le _)) le_rfl (s le_rfl)
    rw [exc]
    linarith [len_mono (le_refl (sheaf X)) (sup_le_sup_right l' (sheaf D ⊔ I)) (s (by order)), len_sup_eq (sheaf X) (sheaf Y) (sheaf D ⊔ I),
      len_sup_eq (sheaf X ⊔ sheaf Y) (sheaf D) I, mono (sheaf_mono v l), len_sheaf S b.1 top i b.2, len_sheaf S y.1 top i y.2, len_sheaf S d.1 top i d.2]
  have a := len_sup_eq (sheaf X₁ ⊔ sheaf X₂) (sheaf Y₁ ⊔ sheaf Y₂) (sheaf D ⊔ I)
  have b := len_mono (le_sup_left (a := sheaf X₁ ⊔ sheaf X₂) (b := sheaf Y₁ ⊔ sheaf Y₂)) (le_refl (sheaf D ⊔ I)) (s le_sup_right)
  have c := len_sup_le (F := sheaf X₁) (F' := sheaf X₂) (G := sheaf Y₁ ⊔ sheaf Y₂ ⊔ (sheaf D ⊔ I)) (s (by order)) (s (by order))
  have z := mono (bot_le (a := sheaf Y₁ ⊔ sheaf Y₂)); simp only [bot_len] at z
  linarith [near x₁ y₁ v₁ le_sup_left, near x₂ y₂ v₂ le_sup_right, mono (sup_le (sheaf_mono u u₁) (sheaf_mono u u₂))]

variable [C.Wide] [C.Subadditive] [C.Flat]

variable (C) in
theorem exists_fin_within (h : IsOpenProfile ψ) (p : 0 < η) : ∃ χ, C.Fin χ ∧ Within χ ψ ∧ mass ψ - η < mass χ := by
  obtain ⟨φ, w, m, -⟩ := h.exists_within p
  obtain ⟨χ, e, a, b⟩ := C.exists_elementary w h
  exact ⟨χ, e.fin, b, m.trans_le (mass_mono w.1 b.1 (a.le b.isOpen))⟩

theorem embed (d : Disjoint F.sites F'.sites) (d₁ : Disjoint H.sites F.sites) (d₂ : Disjoint H.sites F'.sites) (b' : C.Fin B') (p : C.Fin P)
    (top : sat (sheaf (H.K B') ⊔ sheaf (H.K P)) = ⊤) (f : C.Fin ψ) (hη : 0 < η) : ∀ᶠ α in C.thin, ∀ w, mass ψ + mass α < w → w ≤ F.width →
      mass α * (height (sheaf (H.K B') ⊔ sheaf (H.K P)) - η) ≤
        F.width * Sheaf.len (sheaf (F.K ψ ⊓ F.T w)) (sheaf (F'.Γ (F.K α)) ⊔ (sheaf (H.K B') ⊔ sheaf (H.K P))) := by
  obtain ⟨χ, wi, -, m⟩ := f.1.exists_within hη
  obtain ⟨δ, q, lead⟩ := Factor.leading (C := C) wi f.1
  filter_upwards [C.eventually_diagonal q] with α a w lt l
  have sec := (Sec.of C (H.bundle_kernel_of_finite b')).sup (Sec.of C (H.bundle_kernel_of_finite p))
  have t := sec.height; rw [top, rk_top, Nat.card_unique, Nat.cast_one] at t
  have t' := (((t.sub (tendsto_jets (fun G => by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) t wi.1.adj)).sub_const η).const_mul (mass α)).sub (tendsto_h1_adj (w := w - mass α) f (by linarith))
  simp only [sub_zero] at t'
  refine le_of_tendsto_of_tendsto t' (((Sec.of C (F.bundle_kernel_inf_truncation f l).1).len ((Sec.const (F'.const_Γ _)).sup sec) (by rw [Hom.map_sup, top]; simp)).const_mul _) ?_
  filter_upwards [wide_disjoint F.countable, wide_disjoint F'.countable] with G e₁ e₂
  have cN : C.Const (G.Γ (H.K B') ⊔ G.Γ (H.K P)) := by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))
  have oN : On F.sitesᶜ (G.Γ (H.K B') ⊔ G.Γ (H.K P)) := by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))
  have oN' : On F'.sitesᶜ (G.Γ (H.K B') ⊔ G.Γ (H.K P)) := by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))
  have eE : G.Γ (F.K ψ ⊓ F.T w) = F.Γ (G.K (Z.adj ψ)) ⊓ F.T w := by rw [G.Γ_inf, G.Γ_eq (F.T w), Factor.symm e₁ f.1]
  have le : G.Γ (F.K ψ ⊓ F.T w) ≤ F.K α ⊔ G.K (Z.adj χ) := (G.Γ_mono inf_le_left).trans (by simpa using lead e₁ a.thin .zero .zero)
  have cE := G.const_Γ (F.K ψ ⊓ F.T w)
  have oE : On F'.sitesᶜ (G.Γ (F.K ψ ⊓ F.T w)) := by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))
  generalize G.Γ (H.K B') ⊔ G.Γ (H.K P) = N, G.Γ (F.K ψ ⊓ F.T w) = E at *
  have r₁ : rk (E ⊓ (N ⊔ F'.Γ (F.K α))) ≤ rk (E ⊓ (N ⊔ F.K α)) := by
    have := h0_bot_le (Class.inf _ (C.subbundle_of_const cE) (Class.sup _ (C.subbundle_of_const cN) (F.bundle_kernel_of_finite a.fin))) F'.width_pos.le
    rw [← F'.rk_Γ (E ⊓ (N ⊔ F.K α)), F'.Γ_inf, F'.Γ_eq E, F'.Γ_sup_const (F.indep' (A := N) (B := F.K α))] at this
    exact le_of_mul_le_mul_left this F'.width_pos
  have r₂ : exc E (F.K α) + (1 - rk (F.K α)) * (rk (G.K (Z.adj χ) ⊔ N) - rk N - rk (G.K (Z.adj χ))) ≤ exc E (F'.Γ (F.K α) ⊔ N) := by
    have := excess_sup_right_le (F.K α ⊔ G.K (Z.adj χ)) (E ⊔ F.K α) N
    rw [excess_of_ge₂ (sup_le le le_sup_left), excess_of_ge₂ (sup_le_sup_right (sup_le le le_sup_left) _), sup_assoc, sup_assoc,
      (F.indep (A := F.K α) (B := G.K (Z.adj χ) ⊔ N)).rk_sup, (F.indep (A := F.K α) (B := G.K (Z.adj χ))).rk_sup] at this
    rw [sup_comm N, sup_comm N] at r₁
    rw [excess_eq_rank_sub_rank_inf₂ E (_ ⊔ _), exc]; linarith [rk_sup_add_inf E (F.K α ⊔ N), (F.indep (A := F.K α) (B := N)).rk_sup]
  have r₃ : mass α * rk (G.K (Z.adj ψ)) - h1 ⊥ (G.K (Z.adj ψ)) (w - mass α) ≤ F.width * exc E (F.K α) := by
    rw [excess_eq_rank_sub_rank_inf₂, eE, inf_right_comm, mul_sub, F.rk_Γ_T (G.K (Z.adj ψ)) l, F.rk_Γ_K (G.K (Z.adj ψ)) a.fin.profile l, h0_eq, h0_eq]
    linarith [h1_nonneg (isSubbundlePair_bot₂ (G.bundle_kernel_of_finite f.adj)) w]
  have r₄ : F.width * (1 - rk (F.K α)) = mass α := by
    rw [mul_sub, F.rk_K a.fin.profile, max_eq_left (by linarith [mass_nonneg f.profile])]; ring
  have r₅ : G.width * rk (G.K (Z.adj χ)) ≤ G.width * rk (G.K (Z.adj ψ)) + η := by
    rw [G.rk_K wi.1.adj, G.rk_K f.adj.profile, mass_adj, mass_adj]; grind
  have r₂ := mul_le_mul_of_nonneg_left r₂ F.width_pos.le
  grw [mul_add, ← r₃, ← mul_assoc, r₄] at r₂
  linarith [mul_le_mul_of_nonneg_left r₂ G.width_pos.le, mul_le_mul_of_nonneg_left r₅ a.mass_pos.le]

theorem close (d : Disjoint F.sites F'.sites) {ψ₁ φ₁ ψ₂ φ₂ : Z → ℝ} (p₁ : C.Fin ψ₁) (q₁ : C.Fin φ₁) (p₂ : C.Fin ψ₂) (q₂ : C.Fin φ₂)
    (e : ψ₁ + φ₁ = ψ₂ + φ₂) (m : mass ψ₁ + mass φ₁ ≤ w + w') (l : w ≤ F.width) (pos : 0 < w') (l' : w' ≤ F'.width) (hη : 0 < η) :
    ∀ᶠ α in C.thin, F'.width * (F.width * exc (F.K ψ₁ ⊓ F.T w ⊓ (F'.K φ₁ ⊓ F'.T w') ⊔ F.K ψ₂ ⊓ F.T w ⊓ (F'.K φ₂ ⊓ F'.T w')) (F.Γ (F'.K α))) ≤
      mass α * (w + w' - (mass ψ₁ + mass φ₁) + 3 * η) := by
  obtain ⟨χ₁, f₁, w₁, m₁⟩ := exists_fin_within C q₁.1 hη
  obtain ⟨χ₂, f₂, w₂, m₂⟩ := exists_fin_within C q₂.1 hη
  obtain ⟨χ, f, l₁, l₂, lo, hi⟩ : ∃ χ, C.Fin χ ∧ χ ≤ ψ₁ + χ₁ ∧ χ ≤ ψ₂ + χ₂ ∧ mass ψ₁ + mass φ₁ - 2 * η ≤ mass χ ∧ mass χ ≤ w + w' := by
    have a := fin_add p₁ f₁; have b := fin_add p₂ f₂
    have l := add_le_add (le_refl ψ₁) (w₁.le q₁.1)
    refine ⟨_, (a.lattice b).2.1, inf_le_left, inf_le_right, ?_, ?_⟩ <;>
    linarith [mass_sup_add_inf a.profile b.profile, mass_add p₁.profile f₁.profile, mass_add p₂.profile f₂.profile, congrArg mass e,
      mass_add p₁.profile q₁.profile, mass_add p₂.profile q₂.profile, mass_mono (a.profile.inf b.profile) (fin_add p₁ q₁).profile (inf_le_left.trans l),
      mass_mono (a.profile.sup b.profile) (fin_add p₁ q₁).profile (sup_le l (e ▸ add_le_add le_rfl (w₂.le q₂.1)))]
  have lead {ψ φ χ'} (p : C.Fin ψ) (q : C.Fin φ) (wi : Within χ' φ) (le : χ ≤ ψ + χ') : ∀ᶠ α in C.thin, ∀ᶠ G in wide C,
      G.Γ (F.K ψ ⊓ F.T w ⊓ (F'.K φ ⊓ F'.T w')) ≤ F.Γ (F'.K α ⊓ F'.T w' ⊔ G.K (Z.adj χ) ⊓ F'.T w') ⊓ F.T w := by
    obtain ⟨δ, pδ, lead⟩ := Factor.leading (C := C) wi q.1
    filter_upwards [C.eventually_diagonal pδ] with α a
    filter_upwards [wide_disjoint F.countable, wide_disjoint F'.countable] with G e₁ e₂
    have := lead e₂ a.thin .zero p.adj.profile
    grw [F'.K_zero, inf_top_eq, zero_add, Flow.shift_one, ← adj_add, G.K_anti f.adj.profile (p.profile.add wi.1).adj (adj_mono le)] at this
    grw [← sup_inf_layer (F'.indep (A := F'.K α) (B := G.K (Z.adj χ))) F'.indep, ← F.Γ_mono (inf_le_inf this le_rfl)]
    simp only [G.Γ_inf, F.Γ_inf]
    rw [G.Γ_eq (F.T w), G.Γ_eq (F'.T w'), F.Γ_eq (F'.T w'), F.Γ_eq (G.Γ (F'.K φ)), Factor.symm e₁ p.1]; order
  filter_upwards [lead p₁ q₁ w₁ l₁, lead p₂ q₂ w₂ l₂, F'.jets pos l' hη, C.eventually_diagonal one_pos] with α h₁ h₂ ⟨mα, _, jet⟩ a
  have bd {ψ φ} (p : C.Fin ψ) (q : C.Fin φ) := Class.inf _ (F.bundle_kernel_inf_truncation p l).1 (F'.bundle_kernel_inf_truncation q l').1
  have t := (((Sec.of C (bd p₁ q₁)).sup (Sec.of C (bd p₂ q₂))).sup (Sec.const (F.const_Γ (F'.K α)))).rk
  rw [Hom.map_sup, Hom.map_sup, sat_sheaf (bd p₁ q₁), sat_sheaf (bd p₂ q₂), sat_sheaf (F.neutral_Γ _).1] at t
  refine le_of_tendsto (((t.sub_const _).const_mul _).const_mul _) ?_
  filter_upwards [h₁, h₂, wide_disjoint F.countable, wide_disjoint F'.countable] with G h₁ h₂ e₁ e₂
  have sq := F'.subq_K_inf_T (F'.bundle_kernel_of_finite a.fin) w'
  have ad := adds_layer (isSubbundlePair_bot₂ (G.bundle_kernel_of_finite f.adj)) sq (On.indep_compl (S := G.sites) (Class.prod _ (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_)))) (Class.prod _ (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_)))))
  simp only [Lin.Sub.pow_unit, bot_inf_eq, sup_bot_eq] at ad
  have r₁ := ad.h0_le (a := -mass χ) ((slopesLe_iff (isSubbundlePair_bot₂ (G.bundle_kernel_of_finite f.adj))).2 (by simpa using (G.h0_K_comass f.adj.1).le)) w
  grw [rk_bot, sub_zero, mul_le_of_le_one_left (h0_nonneg sq _) (rk_le_one _), h0_le_add sq (v := -w') (by linarith), jet,
    F'.rk_jets a.fin.profile mα l'] at r₁
  have r₂ := h0_subadd (isSubbundlePair_bot₂ (F'.bundle_kernel_inf_truncation a.fin l').1) ad.isSubbundlePair_tensor w
  rw [← F.rk_Γ_T (F'.K α ⊓ F'.T w' ⊔ G.K (Z.adj χ) ⊓ F'.T w') l, ← F.rk_Γ_T (F'.K α ⊓ F'.T w') l] at r₂
  have r₃ := excess_mono₃ (sup_le h₁ h₂) (inf_le_of_left_le (b := F.T w) (F.Γ_mono (inf_le_left (a := F'.K α) (b := F'.T w'))))
  rw [excess_of_ge₂ (inf_le_inf_right _ (F.Γ_mono le_sup_left)), exc] at r₃
  have := F'.width_pos; have := a.mass_pos
  rw [← le_div_iff₀' F'.width_pos, mul_div_right_comm]
  linarith [mul_le_mul_of_nonneg_left r₃ F.width_pos.le, mul_le_mul_of_nonneg_left lo (show 0 ≤ mass α / F'.width by positivity)]

theorem twist (d : Disjoint F.sites F'.sites) (d₁ : Disjoint H.sites F.sites) (d₂ : Disjoint H.sites F'.sites) (b' : C.Fin B') (p : C.Fin P)
    (top : sat (sheaf (H.K B') ⊔ sheaf (H.K P)) = ⊤) (a : C.Fin A) (a' : C.Fin A') (b₁ : C.Fin B₁) (b₂ : C.Fin B₂) (m : mass B₁ + mass B₂ < w)
    (l : mass A + w ≤ F.width) (l' : mass A' + w ≤ F'.width) :
    F.width * Sheaf.len (cr F A B₁ B₂ (mass A + w)) (sheaf (H.K B') ⊔ sheaf (H.K P)) ≤
      F'.width * Sheaf.len (cr F' A' B₁ B₂ (mass A' + w)) (sheaf (H.K B') ⊔ sheaf (H.K P)) := by
  have em {ψ η} := embed (ψ := ψ) (η := η) d d₁ d₂ b' p top; have em' {ψ η} := embed (ψ := ψ) (η := η) d.symm d₂ d₁ b' p top
  have li : Lies H.sites (sheaf (H.K B') ⊔ sheaf (H.K P)) := by (repeat' first | (with_reducible first | assumption | apply Class.inf | apply Class.sup) | ((with_reducible apply lies_sheaf); (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))))
  generalize sheaf (H.K B') ⊔ sheaf (H.K P) = I at *
  have n₁ := mass_nonneg b₁.profile; have n₂ := mass_nonneg b₂.profile; have pw := F.width_pos; have pw' := F'.width_pos
  rw [← sub_nonpos]
  refine ge_of_tendsto (x := 𝓝[>] (0 : ℝ)) (f := fun η => η * ((F.width + 2 * F'.width) * (height I + 1) + 8 * height I))
    (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))) ?_
  filter_upwards [Ioo_mem_nhdsGT (show 0 < w by linarith)] with η ⟨hη, lt⟩
  obtain ⟨V, v, mV⟩ : ∃ V, C.Fin V ∧ mass V = w - η := by
    obtain ⟨α, a⟩ := (C.eventually_diagonal one_pos).exists
    exact ⟨_, (a.fin.smul (div_pos (sub_pos.2 lt) a.mass_pos).le).1, by simp [a.mass_pos.ne']⟩
  have mv := mass_add a.profile v.profile; have mv' := mass_add a'.profile v.profile
  have cl {B} (b : C.Fin B) (m : mass B ≤ w) := close d (fin_add a b) (fin_add a' v) (fin_add a v) (fin_add a' b) (by abel)
    (by linarith [mass_add a.profile b.profile]) l (by linarith [mass_nonneg a'.profile]) l' hη
  obtain ⟨α, ⟨⟨g, sm⟩, em, em'⟩, c₁, c₂⟩ := ((((C.eventually_diagonal one_pos).and (C.eventually_mass_le (ε := η / (1 + η)) (by positivity))).and
    ((em (fin_add a v) hη).and (em' (fin_add a' v) hη))).and ((cl b₁ (by linarith)).and (cl b₂ (by linarith)))).exists
  rw [le_div_iff₀ (by positivity)] at sm; rw [Factor.symm d g.fin.1, g.adj] at em
  have pα := g.mass_pos; have pp := mul_pos pα hη
  have cut (F : GaussianFoundations.Rules.Factor C) (d : Disjoint H.sites F.sites) {A} (a : C.Fin A) (l : mass A + w ≤ F.width) {J}
      (em : ∀ w, mass (A + V) + mass α < w → w ≤ F.width → mass α * (height I - η) ≤ F.width * Sheaf.len (sheaf (F.K (A + V) ⊓ F.T w)) J) :
      ∃ U, Bdl U ∧ On F.sites U ∧ U ≤ F.K (A + V) ⊓ F.T (mass A + w) ∧ F.width * rk U = mass α * (1 + η) ∧
        F.width * (Sheaf.len (sheaf U) I - Sheaf.len (sheaf U) J) ≤ mass α * η * (height I + 1) := by
    have le : mass (A + V) + mass α * (1 + η) ≤ mass A + w := by linarith [mass_add a.profile v.profile]
    have r := F.rk_K_T (fin_add a v).profile (le.trans l); rw [add_sub_cancel_left, max_eq_left (by positivity)] at r
    have b := (F.bundle_kernel_inf_truncation (fin_add a v) (le.trans l)).1
    refine ⟨_, b, by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_)), inf_le_inf_left _ (F.T_mono le), r, ?_⟩
    rw [len_sheaf H.sites b top, mul_sub, ← mul_assoc, r]; linarith [em _ (by linarith) (le.trans l)]
  obtain ⟨U, u, o, le, r, e⟩ := cut F d₁ a l em
  obtain ⟨U', u', o', le', r', e'⟩ := cut F' d₂ a' l' em'
  have oH := On.compl o d₁; have oH' := On.compl o' d₂
  have bd {B} (b : C.Fin B) := (F.bundle_kernel_inf_truncation (fin_add a b) l).1; have bd' {B} (b : C.Fin B) := (F'.bundle_kernel_inf_truncation (fin_add a' b) l').1
  have x {B} (b : C.Fin B) : (Bdl ⊓ On H.sitesᶜ) (F.K (A + B) ⊓ F.T (mass A + w) ⊓ U') :=
    ⟨Class.inf _ (bd b) u', Class.inf _ (On.compl (Class.inf _ (F.on_K _) (F.on_T _)) d₁) oH'⟩
  have y {B} (b : C.Fin B) : (Bdl ⊓ On H.sitesᶜ) (F'.K (A' + B) ⊓ F'.T (mass A' + w) ⊓ U) :=
    ⟨Class.inf _ (bd' b) u, Class.inf _ (On.compl (Class.inf _ (F'.on_K _) (F'.on_T _)) d₂) oH⟩
  have cmp := compare (D := F.Γ (F'.K α)) top li ⟨(F.neutral_Γ _).1, F.on_Γ d₁.subset_compl_left (On.compl (F'.on_K _) d₂)⟩
    (x b₁) (x b₂) (y b₁) (y b₂) u' u inf_le_right inf_le_right inf_le_right inf_le_right
  have prod (F F' : GaussianFoundations.Rules.Factor C) (d : Disjoint F.sites F'.sites) (d' : Disjoint H.sites F'.sites) {U φ ψ w} (u : Bdl U) (o : On F'.sites U)
      (b : Bdl (F.K φ ⊓ F.T w)) (b' : Bdl (F.K ψ ⊓ F.T w)) : Sheaf.len (sheaf (F.K φ ⊓ F.T w ⊓ U) ⊔ sheaf (F.K ψ ⊓ F.T w ⊓ U)) I =
        rk U * Sheaf.len (sheaf (F.K φ ⊓ F.T w) ⊔ sheaf (F.K ψ ⊓ F.T w)) I := by
    have k φ := lies_sheaf (Class.inf _ (F.on_K φ) (F.on_T w))
    rw [sheaf_inf b u, sheaf_inf b' u, ← sup_inf_sheaf F.sites _ _ U (k φ) (k ψ) (On.compl o d),
      len_inf_sheaf F'.sites u (le_top.trans top.ge) (Lies.compl (Class.sup _ (k φ) (k ψ)) d.symm) (Lies.compl li d'.symm) o]
  rw [prod F F' d d₂ u' o' (bd b₁) (bd b₂), prod F' F d.symm d₁ u o (bd' b₁) (bd' b₂)] at cmp
  have near {B X D} (b : C.Fin B) (m : mass B ≤ w) (c : F'.width * (F.width * exc (X ⊓ (F'.K (A' + V) ⊓ F'.T (mass A' + w)) ⊔
      F.K (A + V) ⊓ F.T (mass A + w) ⊓ (F'.K (A' + B) ⊓ F'.T (mass A' + w))) D) ≤
        mass α * (mass A + w + (mass A' + w) - (mass (A + B) + mass (A' + V)) + 3 * η)) :
      F'.width * (F.width * (exc (X ⊓ U' ⊔ F'.K (A' + B) ⊓ F'.T (mass A' + w) ⊓ U) D - rk (F'.K (A' + B) ⊓ F'.T (mass A' + w) ⊓ U))) ≤ mass α * η * 4 := by
    grw [← excess_mono₃ (sup_le_sup (inf_le_inf le_rfl le') (inf_le_inf le le_rfl)) le_rfl, inf_comm U, mv', mV, mass_add a.profile b.profile] at c
    have k := F'.rk_K_T (fin_add a' b).profile l'
    rw [mass_add a'.profile b.profile, max_eq_left (by linarith)] at k
    rw [(On.indep (Class.inf _ (F'.on_K _) (F'.on_T _)) o d.symm).rk_inf]
    linarith [congrArg₂ (· * ·) k r, mul_le_mul_of_nonneg_left m pp.le]
  have := height_nonneg I
  refine le_of_mul_le_mul_left ?_ (show 0 < mass α * (1 + η) by positivity)
  linear_combination F.width * F'.width * cmp + F.width * e' + 2 * F'.width * e + height I * near b₁ (by linarith) c₁ +
    height I * near b₂ (by linarith) c₂ - F.width * Sheaf.len (cr F A B₁ B₂ (mass A + w)) I * r' +
    F'.width * Sheaf.len (cr F' A' B₁ B₂ (mass A' + w)) I * r + mass α * η * ((F.width + 2 * F'.width) * (height I + 1) + 8 * height I) * hη.le

end GaussianFoundations.Cross
end
end

-- Zeros/Crossings/Main.lean
section
noncomputable section
namespace GaussianFoundations.Cross
open Filter Topology Rules Square Sheaf Metric
open scoped Pointwise
variable {L : Lin} [World L] [Sheaves L] {Z : Flow} {C : Square L Z} {A A' B₁ B₂ B' P' P : Z → ℝ} [C.Wide] [C.Subadditive] [C.Flat]

theorem Crossing.plain (h : Crossing C 0 B' P) (H : GaussianFoundations.Rules.Factor C) (m : mass (0 + B' + P) < H.width) :
    sat (sheaf (H.K B') ⊔ sheaf (H.K P)) = ⊤ ∧ H.width * height (sheaf (H.K B') ⊔ sheaf (H.K P)) = C.cross 0 B' P ∧
      H.width * (1 - rk (H.K B')) = mass B' := by
  refine ⟨by simpa [cr, H.T_width] using h.saturation_crossing H m le_rfl, by simpa [cr, H.T_width] using h.length_crossing H m le_rfl, ?_⟩
  have := h.masses; simp only [zero_add] at this m
  rw [mul_sub, H.rk_K h.2.profile, max_eq_left (by linarith)]; ring

theorem Crossing.key (h : Crossing C A B₁ B₂) (a' : C.Fin A') (k : Crossing C 0 B' P) (p' : C.Fin P') (f₁ : Fits C.box P' B' B₁)
    (f₂ : Fits C.box P P' (Z.adj B₂)) {F H : GaussianFoundations.Rules.Factor C} (d : Disjoint H.sites F.sites) (m : mass (A + B₁ + B₂) < F.width)
    (m' : mass (0 + B' + P) < H.width) : (1 - rk (H.K B')) * C.cross A' B₁ B₂ + F.width *
      Sheaf.len (sheaf (F.K A ⊓ F.T F.width) ⊓ (cr F A B₁ B₂ F.width ⊔ (sheaf (H.K B') ⊔ sheaf (H.K P)))) (cr F A B₁ B₂ F.width ⊔ sheaf (H.K B')) ≤
        (1 - rk (H.K B')) * C.cross A B₁ B₂ := by
  have top := (k.plain H m').1
  have h' : Crossing C A' B₁ B₂ := { h with twist := a' }
  have ms {A} (a : C.Fin A) : mass (A + B₁ + B₂) = mass A + mass B₁ + mass B₂ := by
    rw [mass_add (a.profile.add h.2.profile) h.3.profile, mass_add a.profile h.2.profile]
  have := mass_nonneg h.2.profile; have := mass_nonneg h.3.profile
  have eq {A} (h : Crossing C A B₁ B₂) {F : GaussianFoundations.Rules.Factor C} (d : Disjoint H.sites F.sites) {w} (m : mass (A + B₁ + B₂) < w) (l : w ≤ F.width) :
      F.width * Sheaf.len (sheaf (F.K A ⊓ F.T w)) (cr F A B₁ B₂ w ⊔ (sheaf (H.K B') ⊔ sheaf (H.K P))) +
        F.width * Sheaf.len (cr F A B₁ B₂ w) (sheaf (H.K B') ⊔ sheaf (H.K P)) = (w - mass A) * height (sheaf (H.K B') ⊔ sheaf (H.K P)) := by
    rw [← mul_add, ← len_sup_eq, sup_eq_left.2 (le_sheaf (F.bundle_kernel_inf_truncation h.1 l).1 (h.saturation_crossing F m l).le), len_sheaf H.sites (F.bundle_kernel_inf_truncation h.1 l).1 top,
      ← mul_assoc, F.rk_K_T h.1.profile l, max_eq_left (by linarith [ms h.1])]
  have e := len_inf_eq (sheaf (F.K A ⊓ F.T F.width)) (cr F A B₁ B₂ F.width ⊔ (sheaf (H.K B') ⊔ sheaf (H.K P))) (cr F A B₁ B₂ F.width ⊔ sheaf (H.K B'))
  rw [inf_of_le_right (sup_le_sup_left (le_sup_left (a := sheaf (H.K B')) (b := sheaf (H.K P))) (cr F A B₁ B₂ F.width)), len_sup_sheaf F.sites (H.bundle_kernel_of_finite k.2) ((sat_sheaf_le _).trans (h.saturation_crossing F m le_rfl).ge)] at e
  rw [← h.length_crossing F m le_rfl]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have lt : mass (A' + B₁ + B₂) < mass A' + (F.width - mass A) := by linarith [ms a', ms h.1]
  obtain ⟨F', le, d₁, d₂, l⟩ := ((h'.le_len k.2 p' k.3 f₁ f₂ H lt hε).and ((wide_disjoint F.countable).and
    ((wide_disjoint H.countable).and (wide_gt (mass A' + (F.width - mass A)))))).exists
  have t := Cross.twist (w := F.width - mass A) d₁ d d₂ k.2 k.3 top h.1 a' h.2 h.3 (by linarith [ms h.1]) (by simp) l.le
  rw [add_sub_cancel] at t
  linarith [eq h d m le_rfl, eq h' d₂ lt l.le, congrArg (F.width * ·) e]

instance : C.Spreads where
  out F {A B₁ B₂ B' P' P Y} a b₁ b₂ b' p' p z z' f₁ f₂ m y lo hi := by
    have h : Crossing C A B₁ B₂ := ⟨a, b₁, b₂, z⟩; have k : Crossing C 0 B' P := ⟨.zero, b', p, z'⟩
    obtain ⟨H, d, oY, m'⟩ := ((wide_disjoint F.countable).and ((wide_off Y).and (wide_gt (C := C) (mass (0 + B' + P))))).exists
    obtain ⟨top, e₁, e₂⟩ := k.plain H m'
    have key := nonpos_of_mul_nonpos_right ((add_le_iff_nonpos_right _).1 (h.key a k p' f₁ f₂ d.symm m m')) F.width_pos
    have s := h.saturation_crossing F m le_rfl; have i := h.inf_K F F.width
    simp only [cr, F.T_width, inf_top_eq] at key s i
    have sY := (sat_sheaf_le Y).trans (hi.trans s.ge)
    have key := le_of_len_le ((Lax.mono _ inf_le_left).trans ((sat_sheaf_le _).trans (s.ge.trans (Lax.mono _ le_sup_left)))) key
    have e := len_sup_eq (sheaf Y) (sheaf (F.K (A + B₁))) (sheaf (H.K B') ⊔ sheaf (H.K P))
    rw [sup_eq_left.2 (sheaf_mono y lo), len_sheaf H.sites y top, len_sheaf H.sites (F.bundle_kernel_of_finite h.fin₁) top] at e
    have le : Sheaf.len (sheaf Y) (sheaf (F.K (A + B₁)) ⊔ sheaf (F.K (A + B₂)) ⊔ sheaf (H.K B')) ≤
        Sheaf.len (sheaf Y) (sheaf (F.K (A + B₁)) ⊔ (sheaf (H.K B') ⊔ sheaf (H.K P))) := by
      rw [← len_self_inf _ (_ ⊔ (_ ⊔ _))]
      exact len_mono le_rfl ((inf_le_inf (sheaf_mono (F.bundle_kernel_of_finite a) hi) (sup_le_sup_right le_sup_left _)).trans key) (by rw [Hom.map_inf, Hom.map_sup, top]; simp)
    rw [len_sup_sheaf H.sitesᶜ (H.bundle_kernel_of_finite b') sY (o := by rw [compl_compl]; (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))), Sheaf.len, ← sup_assoc, sup_eq_left.2 (sheaf_mono y lo),
      height_sheaf_sup (F.bundle_kernel_of_finite h.fin₁) (F.bundle_kernel_of_finite h.fin₂), height_sheaf_sup y (F.bundle_kernel_of_finite h.fin₂), i] at le
    rw [← e₁, ← e₂]; linarith [mul_le_mul_of_nonneg_left le H.width_pos.le, congrArg (H.width * ·) e]

variable (C) in
theorem exists_box_eq_zero (a : ℝ) : ∃ c > 0, C.box c a a = 0 := by
  obtain ⟨b, p, z⟩ := C.box_eq_zero one_half_lt_one
  obtain ⟨c, q, l, l'⟩ := ((eventually_gt_atTop 0).and ((eventually_ge_atTop (2 * a)).and (eventually_ge_atTop (a / b)))).exists
  exact ⟨c, q, C.box_le (mul_one c).le (show a ≤ c * (1 / 2) by linarith) ((div_le_iff₀ p).1 l') (by rw [C.isEven.smul q zero_le_one one_half_pos.le p.le, z, mul_zero])⟩

variable [C.Cancels] [C.Composes]

theorem exists_tame_fits (p : IsOpenProfile B₁) (q : IsOpenProfile B₂) {K : Set Z} (c : IsClosed K) (h : ∀ x ∈ tsupport B₁, ∀ y ∈ tsupport B₂, x * y⁻¹ ∉ K) :
    ∃ P, C.Fin P ∧ tsupport P ⊆ Kᶜ ∧ Fits C.box P B₁ B₂ := by
  obtain ⟨P, t, s, one⟩ := C.energy.exists_one_le (IsCompact.mul p.4 (IsCompact.inv q.4)) c.isOpen_compl
    (by rintro _ ⟨x, hx, y, hy, rfl⟩; simpa using h x hx _ hy)
  obtain ⟨a, ha⟩ := p.3; obtain ⟨b, hb⟩ := q.3
  obtain ⟨e, he⟩ := ((IsCompact.mul p.4 (IsCompact.inv q.4)).image ((Z.continuous_exp.inv₀ fun z => (Z.exp_pos z).ne').mul_const b)).bddAbove
  obtain ⟨r, pos, z⟩ := exists_box_eq_zero C (max a e)
  refine ⟨r • P, (t.smul pos.le).1, ((t.within s).smul pos.le).4, fun σ ϑ => ?_⟩
  by_cases x : B₁ (σ * ϑ) = 0; simp [x]
  by_cases y : B₂ ϑ = 0; simp [y]
  have m : σ ∈ tsupport B₁ * (tsupport B₂)⁻¹ := ⟨_, subset_tsupport B₁ x, ϑ⁻¹, by simpa using subset_tsupport B₂ y, by simp⟩
  exact C.box_le (le_mul_of_one_le_right pos.le (one σ m)) (le_max_of_le_left (ha ⟨_, rfl⟩))
    (le_max_of_le_right ((mul_le_mul_of_nonneg_left (hb ⟨_, rfl⟩) (inv_pos.2 (Z.exp_pos σ)).le).trans (he ⟨σ, m, rfl⟩))) z

theorem inf_eq_zero (p : 0 ≤ B₁) (q : 0 ≤ B₂) (d : Disjoint (tsupport B₁) (tsupport B₂)) : B₁ ⊓ B₂ = 0 := funext fun z => by
  rcases Zeros.eq_zero_or_of_disjoint d z with h | h <;> simp [h]; exacts [q z, p z]

theorem cross_le (a : C.Fin A) (a' : C.Fin A') (b₁ : C.Fin B₁) (b₂ : C.Fin B₂) (d : Disjoint (tsupport B₁) (tsupport B₂)) :
    C.cross A' B₁ B₂ ≤ C.cross A B₁ B₂ := by
  have k₁ : IsCompact (tsupport B₁) := b₁.1.4; have k₂ : IsCompact (tsupport (Z.adj B₂)) := b₂.adj.1.4
  obtain ⟨r, pos, hr⟩ := nhds_basis_closedBall.mem_iff.1 ((k₂.mul k₁).inv.isClosed.compl_mem_nhds (x := 1) fun ⟨x, hx, y, hy, e⟩ => by
    have : x ∈ tsupport (B₂ ∘ Homeomorph.inv Z) := tsupport_mul_subset_right hx
    rw [tsupport_comp_eq_preimage] at this
    exact d.notMem_of_mem_left hy (inv_eq_of_mul_eq_one_right (e.trans inv_one) ▸ this))
  have k := isCompact_closedBall (1 : Z) r
  obtain ⟨B', b', c, one, s⟩ := C.energy.bump (inter_mem (closedBall_mem_nhds 1 pos) (((k.mul k₂).mul k₁).isClosed.compl_mem_nhds (by
    rw [mul_assoc]; rintro ⟨x, hx, y, hy, e⟩; exact hr hx (by rwa [Set.mem_inv, inv_eq_of_mul_eq_one_right e]))))
  have b' : C.Fin B' := b'
  obtain ⟨P', p', s', f₁⟩ := exists_tame_fits (C := C) b'.1 b₁.1 (k.mul k₂).isClosed fun x hx y hy m => (s hx).2 ⟨_, m, y, hy, by simp⟩
  obtain ⟨P, p, s'', f₂⟩ := exists_tame_fits (C := C) p'.1 b₂.adj.1 k.isClosed fun x hx y hy m => s' hx ⟨_, m, y, hy, by simp⟩
  have h : Crossing C A B₁ B₂ := ⟨a, b₁, b₂, inf_eq_zero b₁.1.1 b₂.1.1 d⟩
  have k : Crossing C 0 B' P := ⟨.zero, b', p, inf_eq_zero b'.1.1 p.1.1 (Set.disjoint_left.2 fun x m m' => s'' m' (s m).1)⟩
  obtain ⟨H, m'⟩ := (wide_gt (C := C) (mass (0 + B' + P))).exists
  obtain ⟨F, d, m⟩ := ((wide_disjoint H.countable).and (wide_gt (C := C) (mass (A + B₁ + B₂)))).exists
  refine le_of_mul_le_mul_left (le_of_add_le_of_nonneg_left (h.key a' k p' f₁ f₂ d m m') (mul_nonneg F.width_pos.le (len_nonneg ?_)))
    (pos_of_mul_pos_right ((mass_pos b'.profile c one).trans_eq (k.plain H m').2.2.symm) H.width_pos.le)
  exact (Lax.mono _ inf_le_left).trans ((sat_sheaf_le _).trans ((h.saturation_crossing F m le_rfl).ge.trans (Lax.mono _ le_sup_left)))

variable (C) in
theorem exists_crosses : ∃ κ, C.energy.Crosses κ := C.energy.exists_crosses fun _ _ _ a b c d =>
  (cross_le (C := C) .zero a.1 b.1 c.1 d).antisymm (cross_le (C := C) a.1 .zero b.1 c.1 d)

end GaussianFoundations.Cross
end
end

-- Zeros/PeriodicPoints/OrbitPiece.lean
section
noncomputable section
namespace GaussianFoundations.Cross
open Filter Topology Rules Square
variable {L : Lin} [World L] [Sheaves L] {Z : Flow} {C : Square L Z} {A A' B P α φ : Z → ℝ} {ε : ℝ} {F H : GaussianFoundations.Rules.Factor C}

theorem staircase {T : Type*} [Lattice T] [BoundedOrder T] [IsModularLattice T] {X Y : ℕ → T} {D : T} {m : ℕ} (x : Antitone X) (y : Monotone Y)
    (first : X 0 = ⊤) (last : Y m = ⊤) (h : ∀ k < m, D ≤ X (k + 1) ⊔ Y k) : D ≤ (Finset.range (m + 1)).sup fun k => X k ⊓ Y k := by
  suffices D ≤ X m ⊔ (Finset.range m).sup fun k => X k ⊓ Y k by simpa [Finset.range_add_one, last]
  clear last
  induction m with
  | zero => simp [first]
  | succ m ih =>
    refine (le_inf (ih fun k l => h k (by omega)) (h m (by omega))).trans ?_
    rw [sup_comm, sup_inf_assoc_of_le _ (Finset.sup_le fun k l => inf_le_right.trans (le_sup_of_le_right (y (Finset.mem_range_le l)))),
      inf_comm (X m), sup_inf_assoc_of_le _ (x m.le_succ), Finset.range_add_one, Finset.sup_insert]
    order

variable (C) in
def Weight (N c : ℝ) : Prop := ∀ a b, 0 ≤ a → 0 ≤ b → a + N * b ≤ c → C.box 1 a b = 0

variable [C.Wide] [C.Subadditive] [C.Flat]

theorem tower (d : Disjoint H.sites F.sites) (a : C.Fin A) (a' : C.Fin A') (b : IsProfile B) (p : C.Fin P) (f : C.Fin α) (le : A' ≤ A + B)
    (fits : Fits C.box P α (Z.adj B)) (m : mass A' < F.width / 2) :
    F.width * exc (H.K P ⊓ F.K A) (F.Γ (H.K α) ⊔ F.K A') ≤ h1 ⊥ (H.K α) (F.width / 2) := by
  have s := (Sec.const (F.const_Γ (H.K α))).sup (Sec.of C (F.bundle_kernel_of_finite a'))
  have bd := Class.inf _ (H.bundle_kernel_of_finite p) (F.bundle_kernel_of_finite a)
  have t := (((Sec.of C bd).sup s).rk.sub s.rk).const_mul F.width
  simp only [Hom.map_sup, GaussianFoundations.Sheaf.Core.sat_sheaf bd, GaussianFoundations.Sheaf.Core.sat_sheaf (F.bundle_kernel_of_finite a'), GaussianFoundations.Sheaf.Core.sat_sheaf (F.neutral_Γ _).1] at t
  refine (le_of_tendsto_of_tendsto t ((((tendsto_gap a' m).comp tendsto_width).div_atTop tendsto_width).const_add _) ?_).trans (add_zero _).le
  filter_upwards [wide_disjoint F.countable, wide_disjoint H.countable, wide_gt (comass A')] with G d₁ d₂ l
  refine le_of_mul_le_mul_left ?_ G.width_pos
  simpa [G.T_width, gap_adj a', mul_add, mul_div_cancel₀ _ G.width_pos.ne', exc] using turn d₁ d₂ d a a' b p f le fits l le_rfl

theorem tower_corank (d : Disjoint H.sites F.sites) (a : IsProfile A) (f : C.Fin α) (m : mass A ≤ F.width) :
    mass A * (1 - rk (H.K α)) ≤ F.width * (1 - rk (F.Γ (H.K α) ⊔ F.K A)) := by
  have e := F.rk_Γ_K (H.K α) a le_rfl; rw [F.T_width, inf_top_eq] at e
  linarith [congrArg (F.width * ·) (rk_sup_add_inf (F.Γ (H.K α)) (F.K A)), F.rk_Γ (H.K α), (F.rk_K a).trans (max_eq_left (sub_nonneg.2 m)),
    rk_bot (α := L.Sub Unit) ▸ h0_le_add (isSubbundlePair_bot₂ (H.bundle_kernel_of_finite f)) (sub_le_self F.width (mass_nonneg a))]

theorem within_smul {ψ : Z → ℝ} (h : Within φ ψ) {t : ℝ} (p : 0 ≤ t) : Within (t • φ) (t • ψ) := by
  obtain rfl | q := p.eq_or_lt
  · simpa using Within.zero
  · exact ⟨h.1.smul p, h.2.const_smul t, fun σ m => mul_lt_mul_of_pos_left (h.3 σ (tsupport_smul_subset_right (fun _ => t) φ m)) q⟩

theorem piece {Φ : Lin} [Tensor Φ] (x : PPoint C.Const C.Alg Φ) {θ : Z} (period : ∀ X : L.Sub Unit, C.Alg X → x (C.tr θ⁻¹ X) = x X)
    {c q c' : ℝ} (pos : 0 < c) (lt : c < q) (wt : Weight C (Z.exp θ) c') (b : C.Fin B) (f : C.Fin φ) {ψ} (wi : Within φ ψ) (o : IsOpenProfile ψ)
    (one : ψ ≤ 1) (small : ∀ s s', ψ s ≠ 0 → ψ s' ≠ 0 → 1 ≤ B (s * θ⁻¹ * s'⁻¹) ∧ Z.exp s' * q ≤ Z.exp s * c') :
    ∀ᶠ α in C.thin, ∀ (H : GaussianFoundations.Rules.Factor C), ∀ ε > 0, ∀ᶠ F in wide C, c / Z.exp θ * mass φ * (1 - rk (H.K α)) ≤
      F.width * (1 - rk (x (F.Γ (H.K α) ⊔ F.Γ (H.K B)) ⊔ x (F.K ((c / Z.exp θ) • φ)))) + ε := by
  obtain ⟨φ', el, w, w'⟩ := C.exists_elementary wi o
  obtain ⟨m, pm, hm⟩ := ((eventually_gt_atTop 0).and ((tendsto_const_div_atTop_nhds_zero_nat c).eventually (ge_mem_nhds (sub_pos.2 lt)))).exists
  have N := Z.exp_pos θ
  obtain ⟨u, pu, eu⟩ : ∃ u > 0, c = Z.exp θ * (m * u) := ⟨c / Z.exp θ / m, by positivity, by field_simp⟩
  have nn (k : ℕ) : 0 ≤ k * u := by positivity
  have fa (k : ℕ) := (f.smul (nn k)).1; have fb (k : ℕ) := (el.fin.smul (nn k)).1
  have fits (k : ℕ) : ∀ᶠ α in C.thin, Fits C.box ((k * u) • φ') α (Z.adj ((k * u) • φ)) := by
    obtain ⟨δ, p, h⟩ := C.exists_fits (within_smul w (nn k)) (fb k).1
    exact (C.eventually_diagonal p).mono fun α a => by simpa using h 1 1 α a.thin
  filter_upwards [(Finset.range (m + 1)).eventually_all.2 fun k _ => fits (m - k), C.eventually_diagonal one_pos] with α fits a H ε hε
  filter_upwards [wide_disjoint H.countable, wide_gt (2 * mass ((m * u) • φ)), (((tendsto_h1 (isSubbundlePair_bot₂ (H.bundle_kernel_of_finite a.fin))).comp
    (tendsto_width.atTop_div_const two_pos)).const_mul (m + 1 : ℝ)).eventually (ge_mem_nhds (by simpa using hε))] with F d l e
  rw [show c / Z.exp θ = m * u by rw [eu]; field_simp]
  have anti (F : GaussianFoundations.Rules.Factor C) {φ} (p : IsProfile φ) : Antitone fun k : ℕ => x (F.K ((k * u) • φ)) := fun j k l =>
    x.mono (F.alg_K _) (F.alg_K _) (F.K_anti (p.smul (nn j)) (p.smul (nn k)) fun σ => mul_le_mul_of_nonneg_right (by gcongr) (p.nonneg σ))
  have st := staircase (D := x (F.Γ (H.K B))) (m := m) (Y := fun k => x (H.K (((m - k : ℕ) * u) • φ'))) (anti F w.1)
    (fun j k l => anti H w'.1 (by omega)) (by simp) (by simp) fun k l => by
    have t := Factor.triangle d b.1 ((fb (m - k)).profile.shift θ⁻¹) (fa (k + 1)).profile (fun σ ϑ => ?_) .zero .zero
    · simp only [Factor.K_zero, inf_top_eq, zero_add] at t
      refine (x.mono (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) t).trans ?_
      rw [← period (H.K _) (H.alg_K _), H.tr_K (fb _).profile, sup_comm]
      refine (eq_of_le_of_rk_le (x.sup_le (F.alg_K _) (H.alg_K _)) ?_).ge
      rw [x.rk_eq (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))), Indep.rk_sup F.indep, (x.indep (F.alg_K _) (H.alg_K _) F.indep).rk_sup, x.rk_eq (F.alg_K _), x.rk_eq (H.alg_K _)]
    simp only [Flow.shift, inv_inv, Pi.smul_apply, smul_eq_mul]
    by_cases z₁ : φ' (σ * ϑ * θ) = 0; simp [z₁]
    by_cases z₂ : φ ϑ = 0; simp [z₂]
    have n₁ := ((w'.1.nonneg _).trans_lt (w'.3 _ (subset_tsupport φ' z₁))).ne'
    have n₂ := ((wi.1.nonneg _).trans_lt (wi.3 _ (subset_tsupport φ z₂))).ne'
    obtain ⟨hB, hq⟩ := small _ _ n₁ n₂
    have hq' := le_of_mul_le_mul_left (small _ _ n₂ n₂).2 (Z.exp_pos _)
    have ps := Z.exp_pos σ
    refine C.box_le (by simpa using hB) (mul_le_of_le_one_right (nn _) ((w'.le o _).trans (one _)))
      (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (nn _) ((wi.le o _).trans (one _))) (by positivity)) ?_
    rw [C.isEven.symm]; refine wt _ _ (by positivity) (nn _) (le_of_mul_le_mul_left ?_ (pos.trans lt))
    have hq : q * (Z.exp σ)⁻¹ ≤ Z.exp θ * c' := by
      rw [mul_inv_le_iff₀ ps]; simp only [Flow.exp_mul] at hq; exact le_of_mul_le_mul_left (by linarith) (Z.exp_pos ϑ)
    have pc := (pos.trans lt).trans_le hq'
    rw [show c / m = Z.exp θ * u by rw [eu]; field_simp, eu] at hm
    calc _ ≤ Z.exp θ * c' * ((k + 1 : ℕ) * u) + c' * (Z.exp θ * ((m - k : ℕ) * u)) := by rw [mul_add, ← mul_assoc]; gcongr ?_ * _ + ?_ * _
      _ ≤ _ := by push_cast [l.le]; linarith [mul_le_mul_of_nonneg_left hm pc.le]
  have aN : C.Alg (F.Γ (H.K α) ⊔ F.K ((m * u) • φ)) := by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))
  have near (s : Finset ℕ) (h : s ⊆ .range (m + 1)) : F.width * exc (s.sup fun k => x (F.K ((k * u) • φ)) ⊓ x (H.K (((m - k : ℕ) * u) • φ')))
      (x (F.Γ (H.K α) ⊔ F.K ((m * u) • φ))) ≤ s.card * h1 ⊥ (H.K α) (F.width / 2) := by
    have := F.width_pos
    induction s using Finset.induction with
    | empty => simp [excess_eq_zero₂.2 bot_le]
    | insert k s n ih =>
      obtain ⟨h, h'⟩ := Finset.insert_subset_iff.1 h
      grw [Finset.sup_insert, excess_sup_le₂, mul_add, ih h', inf_comm, ← x.map_inf_of_indep (H.alg_K _) (F.alg_K _) H.indep, x.exc_point_le₂ (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) aN,
        tower d (fa k) (fa m) (fa (m - k)).profile (fb _) a.fin (by rw [← add_smul, Nat.cast_sub (Finset.mem_range_succ_iff.1 h)]; ring_nf; rfl)
          (fits k h) (by linarith), Finset.card_insert_of_notMem n]
      push_cast; linarith
  have := F.width_pos
  have near := near _ subset_rfl; grw [← excess_mono₃ st le_rfl, Finset.card_range, Nat.cast_succ] at near
  have r := rk_mono (sup_le_sup_left (x.sup_le (C.const_alg (F.const_Γ (H.K α))) (F.alg_K ((m * u) • φ))) (x (F.Γ (H.K B))))
  rw [exc, x.rk_eq aN] at near
  rw [x.map_sup (F.const_Γ _) (F.const_Γ _), sup_comm (x (F.Γ _)), sup_assoc, ← mass_smul]
  linarith [tower_corank d (fa m).profile a.fin (by linarith), mul_le_mul_of_nonneg_left r F.width_pos.le, show (m + 1 : ℝ) * h1 ⊥ (H.K α) (F.width / 2) ≤ ε from e]

end GaussianFoundations.Cross
end
end

-- Zeros/PeriodicPoints/Main.lean
section
noncomputable section
namespace GaussianFoundations.Cross
open Filter Topology Rules Square MeasureTheory Metric Set
open scoped Pointwise
variable {L : Lin} [World L] [Sheaves L] {Z : Flow} {C : Square L Z} {ℓ t : ℝ}

def classes (H : Subgroup Z) (t : ℝ) : Set Z := {z | ∃ g, ∃ u ∈ H, Z.pos u = t ∧ g * u * g⁻¹ = z}

theorem pos_of_classes {H : Subgroup Z} {z} : z ∈ classes H t → Z.pos z = t := by rintro ⟨g, u, -, e, rfl⟩; simpa

theorem isCompact_classes {H : Subgroup Z} (c : IsClosed (H : Set Z)) (t) : IsCompact (classes H t) := by
  convert (Z.isCompact_ker.prod ((Z.isCompact_preimage_pos (isCompact_singleton (x := t))).inter_right c)).image
    (f := fun p => p.1 * p.2 * p.1⁻¹) (by fun_prop)
  refine Set.ext fun z => ⟨fun ⟨g, u, m, p, e⟩ => ⟨(Z.phase g, u), ⟨Z.pos_phase g, p, m⟩, ?_⟩, fun ⟨p, m, e⟩ => ⟨_, _, m.2.2, m.2.1, e⟩⟩
  change Z.real _ * g * u * (Z.real _ * g)⁻¹ = z
  rw [mul_inv_rev, ← mul_assoc, mul_inv_eq_iff_eq_mul, ← Z.real_comm _ z, ← e]; group

theorem exists_pieces {H : Subgroup Z} (h : ∀ u ∈ H, |Z.pos u| < ℓ → Z.pos u = 0) {r : ℝ} (p : 0 < r) : ∃ (n : ℕ) (U : Fin n → Set Z),
    (∀ j, IsOpen (U j) ∧ U j ⊆ Z.pos ⁻¹' Ioo 0 ℓ ∧ ∃ z, ∀ s ∈ U j, ∃ u ∈ H, Z.pos u = 0 ∧ dist s (z * u) < r) ∧
    (Pairwise fun j k => ∀ s ∈ U j, ∀ s' ∈ U k, s⁻¹ * s' ∉ H) ∧ ℓ ≤ ∑ j, volume.real (U j) := by
  let I := H ⊓ Z.ker
  let d (z s : Z) := infDist (z⁻¹ * s) I
  have cd z : Continuous (d z) := (continuous_infDist_pt _).comp (continuous_const_mul _)
  have inv z s u (m : u ∈ I) : d z (s * u) ≤ d z s := (le_infDist ⟨1, I.one_mem⟩).2 fun y hy =>
    (infDist_le_dist_of_mem (I.mul_mem hy m)).trans (by simp [← mul_assoc])
  have ex z : ∃ ρ, volume {s | d z s = ρ} = 0 ∧ ρ ∈ Ioo 0 r := by
    simpa using ((Measure.countable_meas_level_set_pos (μ := volume) (cd z).measurable).dense_compl ℝ).exists_between p
  choose ρ null mem using ex
  have slab := Z.isCompact_preimage_pos (isCompact_Icc (a := 0) (b := ℓ))
  obtain ⟨T, cover⟩ := slab.elim_finite_subcover (fun z => {s | d z s < ρ z}) (fun z => isOpen_lt (cd z) continuous_const)
    fun z _ => mem_iUnion.2 ⟨z, by simpa [d, infDist_zero_of_mem (s := (I : Set Z)) I.one_mem] using (mem z).1⟩
  obtain ⟨n, z, hz⟩ := T.finite_toSet.fin_embedding
  let U j := Z.pos ⁻¹' Ioo 0 ℓ ∩ ({s | d (z j) s < ρ (z j)} ∩ ⋂ i < j, {s | ρ (z i) < d (z i) s})
  have far {j k} (l : j < k) s (m : s ∈ U j) s' (m' : s' ∈ U k) : s⁻¹ * s' ∉ H := fun e => by
    have := inv (z j) s _ ⟨e, h _ e (by have := m.1; have := m'.1; simp at *; grind)⟩
    rw [mul_inv_cancel_left] at this
    exact (this.trans_lt m.2.1).not_gt (mem_iInter₂.1 m'.2.2 j l)
  refine ⟨n, U, fun j => ⟨(isOpen_Ioo.preimage Z.continuous_pos).inter ((isOpen_lt (cd _) continuous_const).inter
    (isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun _ => isOpen_lt continuous_const (cd _))), inter_subset_left, z j, fun s m => ?_⟩,
    fun j k ne s m s' m' e => ne.lt_or_gt.elim (far · s m s' m' e) (far · s' m' s m (by simpa using H.inv_mem e)), ?_⟩
  · obtain ⟨u, hu, l⟩ := (infDist_lt_iff ⟨1, I.one_mem⟩).1 m.2.1
    exact ⟨u, hu.1, hu.2, by rw [← dist_mul_left (z j), mul_inv_cancel_left] at l; exact l.trans (mem _).2⟩
  · refine le_trans ((ENNReal.ofReal_le_iff_le_toReal ((measure_mono (iUnion_subset (s := U) fun j => inter_subset_left.trans (preimage_mono Ioo_subset_Icc_self))).trans_lt
      slab.measure_lt_top).ne).1 ?_) (measureReal_iUnion_fintype_le U)
    refine le_trans (by simp [Z.volume_preimage_pos]) (measure_mono_ae (s := Z.pos ⁻¹' Ioo 0 ℓ) ?_)
    filter_upwards [ae_all_iff.2 fun j => measure_eq_zero_iff_ae_notMem.1 (null (z j))] with s ne m
    obtain ⟨y, hy, l⟩ := mem_iUnion₂.1 (cover (Ioo_subset_Icc_self m))
    obtain ⟨j, rfl⟩ := hz.ge hy
    obtain ⟨j, l, least⟩ := wellFounded_lt.has_min {j | d (z j) s < ρ (z j)} ⟨j, l⟩
    exact mem_iUnion.2 ⟨j, m, l, mem_iInter₂.2 fun i l => (lt_or_gt_of_ne (ne i)).resolve_left (least i · l)⟩

variable {β : Type} [Fintype β] {Φ : β → Lin} [∀ i, Tensor (Φ i)]

structure Orbits (x : ∀ i, PPoint C.Const C.Alg (Φ i)) (H : β → Subgroup Z) (ℓ : ℝ) : Prop where
  closed (i) : IsClosed (H i : Set Z)
  length (i) : ∀ u ∈ H i, |Z.pos u| < ℓ → Z.pos u = 0
  period (i) : ∀ u ∈ H i, ∀ X : L.Sub Unit, C.Alg X → x i (C.tr u X) = x i X
  independent (n : β → ℕ) (A : ∀ i, Fin (n i) → Z → ℝ) : (∀ i j, IsProfile (A i j) ∧ Continuous (A i j) ∧ tsupport (A i j) ⊆ Z.pos ⁻¹' Ioo 0 ℓ) →
    (∀ i, Pairwise fun j k => ∀ s ∈ tsupport (A i j), ∀ s' ∈ tsupport (A i k), s⁻¹ * s' ∉ H i) → ∀ ε > 0, ∃ᶠ F in wide C,
    ∀ X Y, ∑ i, ∑ j, F.width * (1 - rk (x i (F.Γ X ⊔ F.Γ Y) ⊔ x i (F.K (A i j)))) ≤ F.width * (1 - rk (F.Γ X ⊔ F.Γ Y)) + ε

theorem le_of_forall_mul {a b : ℝ} (k : ℝ) (h : ∀ ε > 0, a ≤ b + k * ε) : a ≤ b :=
  le_of_forall_pos_le_add fun _ p => let ⟨ε, q, l⟩ := exists_pos_mul_lt p k; by linarith [h ε q]

variable [C.Wide] [C.Subadditive] [C.Flat] [C.Cancels] [C.Composes] {x : ∀ i, PPoint C.Const C.Alg (Φ i)} {H : β → Subgroup Z} {κ : Measure Z} {w : ℝ}

set_option maxHeartbeats 400000 in
theorem Orbits.le_integral (h : Orbits x H ℓ) (k : C.energy.Crosses κ) (ex : ∀ i, ∃ θ ∈ H i, Z.pos θ = t) (wt : Weight C (Real.exp t) w)
    {B} (b : C.energy.Tame B) (off : 1 ∉ tsupport B) (one : ∀ i, ∀ z ∈ classes (H i) (-t), 1 < B z) {c : ℝ} (pos : 0 < c) (lt : c < w) :
    c / Real.exp t * (Fintype.card β * ℓ) ≤ ∫ z, B z ∂κ := by
  choose θ mθ pθ using ex
  have eθ i : Z.exp (θ i) = Real.exp t := congrArg Real.exp (pθ i)
  obtain ⟨q, l, l'⟩ := exists_between lt
  obtain ⟨δ, pδ, sδ⟩ := (isCompact_iUnion fun i => isCompact_classes (h.closed i) (-t)).exists_thickening_subset_open
    (isOpen_lt (continuous_const (y := (1 : ℝ))) b.2) (iUnion_subset fun i _ m => one i _ m)
  obtain ⟨r, pr, r₁, r₂⟩ := ((eventually_lt_nhds (half_pos pδ)).and ((Continuous.tendsto' (f := fun r => Real.exp (2 * r) * q) (by fun_prop) 0 q
    (by simp)).eventually (ge_mem_nhds l'))).exists_gt
  choose n U hU far full using fun i => exists_pieces (h.length i) pr
  refine le_of_forall_mul (c / Real.exp t * ∑ i, (n i : ℝ) + 1) fun η hη => ?_
  have o i j : IsOpenProfile ((U i j).indicator fun _ => (1 : ℝ)) := ⟨indicator_nonneg (by simp), (hU i j).1.lowerSemicontinuous_indicator zero_le_one,
    ⟨1, forall_mem_range.2 (indicator_le_self' (by simp))⟩, .intro (Z.isCompact_setOf_pos_mem_Icc 0 ℓ) fun z m => indicator_of_notMem (fun a => m (Ioo_subset_Icc_self ((hU i j).2.1 a))) _⟩
  choose φ f wi m using fun i j => exists_fin_within C (o i j) hη
  have sφ i j : tsupport ((c / Real.exp t) • φ i j) ⊆ U i j := fun z a =>
    mem_of_indicator_ne_zero (((wi i j).1.nonneg z).trans_lt ((wi i j).3 z (tsupport_smul_subset_right (fun _ => c / Real.exp t) (φ i j) a))).ne'
  have loc i j := piece (θ := θ i) (x i) (h.period i _ (inv_mem (mθ i))) pos l (eθ i ▸ wt) b.1 (f i j) (wi i j) (o i j) (indicator_le_self' (by simp)) fun s s' a a' => by
    obtain ⟨z, hz⟩ := (hU i j).2.2
    obtain ⟨u, mu, pu, d⟩ := hz s (mem_of_indicator_ne_zero a); obtain ⟨u', mu', pu', d'⟩ := hz s' (mem_of_indicator_ne_zero a')
    refine ⟨le_of_lt (sδ (mem_thickening_iff.2 ⟨z * u * (θ i)⁻¹ * (z * u')⁻¹, mem_iUnion.2
      ⟨i, z, _, mul_mem (mul_mem mu (inv_mem (mθ i))) (inv_mem mu'), by simp [pu, pu', pθ], by group⟩, (Z.dist_mul_mul_le ..).trans_lt ?_⟩)), ?_⟩
    · rw [dist_mul_right, dist_inv_inv]; linarith
    · have e := abs_le.1 ((Z.abs_pos_sub_le _ _).trans d.le); have e' := abs_le.1 ((Z.abs_pos_sub_le _ _).trans d'.le)
      rw [Z.pos_mul] at e e'; have := pos.trans l
      grw [Flow.exp, Flow.exp, ← show Real.exp (2 * r) * q ≤ w from r₂, ← mul_assoc, ← Real.exp_add]; gcongr; linarith
  have rad : Zeros.RadonOn {1}ᶜ κ := k.radon
  obtain ⟨δ', pδ', near⟩ := rad.abs_integral_crossCorrelation_sub_le isOpen_compl_singleton (b.within (subset_compl_singleton_iff.2 off)) hη
  obtain ⟨δ'', pδ'', sub⟩ := nhds_basis_closedBall.mem_iff.1 (inter_mem (ball_mem_nhds 1 pδ') ((isClosed_tsupport B).compl_mem_nhds off))
  obtain ⟨α, a, loc⟩ := ((C.eventually_diagonal pδ'').and (eventually_all.2 fun i => eventually_all.2 (loc i))).exists
  obtain ⟨s₁, s₂⟩ := subset_inter_iff.1 ((closure_minimal (s := Function.support α) (t := closedBall 1 δ'') (fun _ => a.thin.near) isClosed_closedBall).trans sub)
  have d := subset_compl_iff_disjoint_right.1 s₂
  have ta : C.energy.Tame α := ⟨a.fin, a.continuous⟩
  have near := (abs_le.1 (near α (ta.within s₁))).2
  rw [show ∫ z, Zeros.corr α B z ∂κ = C.cross 0 α B from (k.len .zero ta b d).symm, show Zeros.comass α = mass α from a.comass] at near
  obtain ⟨G, wG⟩ := (wide_gt (C := C) (mass (0 + α + B))).exists
  obtain ⟨top, e₁, e₂⟩ := Crossing.plain ⟨.zero, a.fin, b.1, inf_eq_zero ta.nonneg b.nonneg d⟩ G wG
  have key : c / Real.exp t * (∑ i, ∑ j, mass (φ i j)) * (1 - rk (G.K α)) ≤ Sheaf.Core.height (Sheaf.Core.sheaf (G.K α) ⊔ Sheaf.Core.sheaf (G.K B)) := by
    refine le_of_forall_mul (∑ i, (n i : ℝ) + 2) fun ε hε => ?_
    have ht := ((Sec.of C (G.bundle_kernel_of_finite a.fin)).sup (Sec.of C (G.bundle_kernel_of_finite b.1))).height; rw [top, rk_top, Nat.card_unique, Nat.cast_one] at ht
    obtain ⟨F, ind, lim, loc⟩ := ((h.independent n (fun i j => (c / Real.exp t) • φ i j)
      (fun i j => ⟨(wi i j).1.smul (by positivity), (wi i j).2.const_smul (c / Real.exp t), (sφ i j).trans (hU i j).2.1⟩)
      (fun i j k ne s a s' a' => far i ne s (sφ i j a) s' (sφ i k a')) ε hε).and_eventually
      ((ht.eventually (ge_mem_nhds (lt_add_of_pos_right _ hε))).and (eventually_all.2 fun i => eventually_all.2 fun j => loc i j G ε hε))).exists
    have := Finset.sum_le_sum (s := .univ) fun i _ => Finset.sum_le_sum (s := .univ) fun j _ => loc i j
    simp only [eθ, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at this ind
    linarith only [this, lim, ind (G.K α) (G.K B)]
  have total : Fintype.card β * ℓ - (∑ i, (n i : ℝ)) * η ≤ ∑ i, ∑ j, mass (φ i j) := by
    refine le_trans ?_ (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (m i j).le)
    simpa [mass, integral_indicator (hU _ _).1.measurableSet, Finset.sum_mul] using Finset.sum_le_sum (s := .univ) fun i _ => full i
  have : c / Real.exp t * ∑ i, ∑ j, mass (φ i j) ≤ ∫ z, B z ∂κ + η := le_of_mul_le_mul_left (by
    linear_combination mul_le_mul_of_nonneg_left key G.width_pos.le + e₁ + near - c / Real.exp t * (∑ i, ∑ j, mass (φ i j)) * e₂) a.mass_pos
  grw [← total] at this; linarith only [this]

theorem Orbits.le_measure (h : Orbits x H ℓ) (k : C.energy.Crosses κ) (n : 0 ≤ ℓ) (p : 0 < t) (ex : ∀ i, ∃ θ ∈ H i, Z.pos θ = t)
    (wt : Weight C (Real.exp t) w) : .ofReal (Fintype.card β * ℓ * w) ≤ κ (⋃ i, classes (H i) t) := by
  rcases le_or_gt w 0 with l | pos
  · simp [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ Fintype.card β * ℓ) l)]
  have c := isCompact_iUnion fun i => isCompact_classes (h.closed i) (-t)
  have at' z (m : z ∈ ⋃ i, classes (H i) (-t)) : Z.pos z = -t := (mem_iUnion.1 m).elim fun _ => pos_of_classes
  have off : ⋃ i, classes (H i) (-t) ⊆ {1}ᶜ := subset_compl_singleton_iff.2 fun m => p.ne' (by simpa using at' _ m)
  refine le_trans ?_ (measure_mono (s := (·⁻¹) ⁻¹' ⋃ i, classes (H i) (-t)) fun z m => ?_); swap
  · obtain ⟨i, g, u, m, p, e⟩ := mem_iUnion.1 m
    exact mem_iUnion.2 ⟨i, g, u⁻¹, inv_mem m, by simp [p], inv_injective (by rw [← show _ = z⁻¹ from e]; group)⟩
  have le {B : Z → ℝ} b o (one : ∀ z ∈ ⋃ i, classes (H i) (-t), 1 < B z) {c} := h.le_integral (c := c) k ex wt b o fun i z m => one z (mem_iUnion.2 ⟨i, m⟩)
  generalize ⋃ i, classes (H i) (-t) = S at *
  rw [← Measure.map_apply measurable_inv c.measurableSet, k.inv, withDensity_apply _ c.measurableSet,
    setLIntegral_congr_fun (g := fun _ => .ofReal (Real.exp t)) c.measurableSet fun z m => by simp [Flow.exp, at' z m, Real.exp_neg], setLIntegral_const,
    ← ofReal_measureReal (k.radon.finite c off).ne, ← ENNReal.ofReal_mul (Real.exp_nonneg t)]
  gcongr ENNReal.ofReal ?_
  obtain ⟨δ, pδ, s⟩ := c.exists_cthickening_subset_open isOpen_compl_singleton off
  have lim := (ENNReal.tendsto_toReal (k.radon.finite c off).ne).comp
    (tendsto_measure_cthickening_of_isClosed ⟨δ, pδ, (k.radon.finite c.cthickening s).ne⟩ c.isClosed)
  refine le_of_tendsto_of_tendsto (b := 𝓝[>] (0 : ℝ)) (f := fun ε => Fintype.card β * ℓ * (w - ε))
    (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp)))
    (tendsto_nhdsWithin_of_tendsto_nhds ((Continuous.tendsto' (f := fun ε => Real.exp t * (1 + 2 * ε)) (by fun_prop) _ _ (by simp)).mul lim)) ?_
  filter_upwards [Ioo_mem_nhdsGT pδ, Ioo_mem_nhdsGT pos] with ε ⟨q, l⟩ ⟨_, l'⟩
  obtain ⟨f, one, cf, sf, r⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen c isOpen_thickening (self_subset_thickening q _)
  have wf := (Zeros.Within.mk f.continuous cf (fun z => (r z).1) (sf.trans (thickening_subset_cthickening ..))).smul (show 0 ≤ 1 + 2 * ε by positivity)
  obtain ⟨B, b, hi, lo⟩ := C.energy.exists_tame_le wf.1 wf.2 wf.3 q
  have sB := (Zeros.tsupport_subset_of_le b.nonneg hi).trans wf.4
  have s := (cthickening_mono l.le _).trans s
  have h₁ := le b (fun m => s (sB m) rfl) (fun z m => by have := lo z; simp [one m] at this; linarith) (sub_pos.2 l') (sub_lt_self _ q)
  have h₂ := norm_setIntegral_le_of_norm_le_const (f := B) (C := 1 + 2 * ε) (k.radon.finite c.cthickening s) fun z _ => by
    rw [Real.norm_of_nonneg (b.nonneg z)]; exact (hi z).trans (mul_le_of_le_one_right (by positivity) (r z).2)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z m => image_eq_zero_of_notMem_tsupport fun a => m (sB a)] at h₂
  have := h₁.trans ((le_abs_self _).trans h₂)
  rw [div_mul_eq_mul_div, div_le_iff₀ (Real.exp_pos t), Measure.real] at this
  simp only [Function.comp]; linarith

end GaussianFoundations.Cross
end
end

-- Integers/LargePrimesUnramified.lean
section
noncomputable section
namespace GaussianFoundations.Integers
open Lin.Sub Filter Topology Galois Places MeasureTheory Set
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {ι : Type} [Finite ι] {Z : Flow} {F : SubField L}

def point (v : L.Place) : Point L (Fib v) := ⟨val v, val_perm v⟩

@[simp] theorem point_apply (v : L.Place) (X : L.Sub ι) : point v X = val v X := rfl

def Unramified (D : PrimeDivisors L Nat.Primes) (F : SubField L) : Prop := ∀ ⦃ι : Type⦄ [Finite ι] ⦃X Y : L.Sub ι⦄, F X → F Y →
  Tendsto (fun x : PrimePlace L => dist (val x.2 X) (val x.2 Y)) (likely D) (𝓝 (dist X Y))

theorem tendsto_ext_iff {L' : Lin} [World L'] [Sheaves L'] [Places L'] (φ : WeakExt L L') {X Y : L.Sub ι} {d : ℝ} :
    Tendsto (fun x : PrimePlace L' => dist (val x.2 (φ X)) (val x.2 (φ Y))) (likely (φ.primes D)) (𝓝 d) ↔
      Tendsto (fun x : PrimePlace L => dist (val x.2 X) (val x.2 Y)) (likely D) (𝓝 d) := by
  simp only [Metric.tendsto_nhds, likely_iff]
  exact forall₂_congr fun ε _ => tendsto_congr fun p => joint_law φ D p (fun _ : Unit => X) (fun _ => Y) (s := {f | ¬dist (f ()) d < ε}) (by measurability)

theorem tendsto_fst_likely : Tendsto Prod.fst (likely D) cofinite := fun _ h => likely_of_ae (Eventually.mono h fun _ m => ae_of_all _ fun _ => m)

theorem Cover.unramified_of [Theory] [HasCopies L] {Θ : Theta L} (N : Cover Θ Z) (h : Unramified D Θ.field) : Unramified D N.field := by
  refine fun ι _ X Y x y => (tendsto_iff_ultrafilter ..).2 fun 𝒰 le => ?_
  have : Unbounded (𝒰 : Filter (PrimePlace L)) :=
    ⟨_, (Nat.cofinite_eq_atTop ▸ Nat.Primes.coe_nat_injective.tendsto_cofinite).comp (tendsto_fst_likely.mono_left le)⟩
  obtain ⟨Ω, _, Λ, _⟩ := UltraOn.exists_tensor 𝒰 (.supported fun x : PrimePlace L => Fib x.2)
  have := Λ.complete Families.closed_supported
  have s {ι : Type} [Finite ι] (X : L.Sub ι) : Families.supported _ fun x : PrimePlace L => val x.2 X :=
    (exists_on X).imp fun _ => .imp_right fun o _ => on_val _ o
  let v : Point L Ω := ⟨⟨⟨fun X => Λ.lim fun x => val x.2 X, by simp, by simp, fun l => by
    rw [← Λ.lim_comap _ (s _)]; exact Λ.lim_mono (s _) (Families.comap _ (s _)) (.of_forall fun _ => Lax.le_comap _ l)⟩,
    fun X => tendsto_nhds_unique (Λ.tendsto_rk (s X)) (by simp)⟩, fun g X => by simp [val_perm, s]⟩
  have lim {ι : Type} [Finite ι] (X Y : L.Sub ι) : Tendsto _ _ (𝓝 (dist (v X) (v Y))) := Λ.tendsto_dist (s X) (s Y)
  have inf {ι : Type} [Finite ι] {X Y : L.Sub ι} (x : Θ.field X) (y : Θ.field Y) : v (X ⊓ Y) = v X ⊓ v Y := by
    have := tendsto_nhds_unique (lim X Y) ((h x y).mono_left le)
    simp only [dist_eq_two_mul_excess, excess_eq_rank_sub_rank_inf₂, Spec.rk_eq] at this
    exact eq_of_le_of_rk_le (v.inf_le X Y) (by rw [Spec.rk_eq]; linarith)
  have map {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X : L.Sub ι} (x : Θ.field X) : v (X.map f) = (v X).map f := by
    have k : v (ker f) = ker f := by simp [v, val_comap]
    have := rk_exact f (v X)
    rw [← k, ← inf x (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))), Spec.rk_eq, Spec.rk_eq] at this
    exact (eq_of_le_of_rk_le (v.map_le X f) (by rw [Spec.rk_eq]; linarith [rk_exact f X])).symm
  have comap {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X : L.Sub κ} (x : Θ.field X) : v (X.comap f) = (v X).comap f := by
    refine eq_of_le_of_rk_le (v.comap_le X f) ?_
    rw [Spec.rk_eq, rk_comap, rk_comap, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, ← v.map_top, ← map f (by simp), ← inf (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) x, Spec.rk_eq, Spec.rk_eq]
  clear_value v
  obtain ⟨Ω', _, _, j, τ, e⟩ := N.facts.extend ⟨⟨⟨fun X => v X, inf, map, comap⟩, fun _ => v.rk_eq _⟩, fun g _ _ => v.map_perm g _⟩
  obtain ⟨g, k⟩ := N.galExt.action.conjugate τ.toSitedFieldEmbedding.toPoint (Point.after ⟨⟨j.toLax.comp v.toLax, by simp⟩, by simp⟩ N.field.incl)
    fun _ _ X m => (e (N.galExt.fixed_action.le m)).symm
  obtain ⟨X, rfl⟩ := N.field.exists_incl x
  obtain ⟨Y, rfl⟩ := N.field.exists_incl y
  convert lim (N.field.incl X) (N.field.incl Y) using 2
  simpa using (congrArg₂ dist (k X) (k Y)).symm

theorem eventually_forall_dist {l : Filter (PrimePlace L)} {S : Set Z} (s : IsCompact S) {B : Z → L.Sub ι} (c : Continuous B) {Y : L.Sub ι}
    (h : ∀ u, Tendsto (fun x : PrimePlace L => dist (val x.2 (B u)) (val x.2 Y)) l (𝓝 (dist (B u) Y))) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ x in l, ∀ u ∈ S, dist (B u) Y < dist (val x.2 (B u)) (val x.2 Y) + ε := by
  have p : 0 < ε / 3 := by positivity
  obtain ⟨t, -, cover⟩ := s.elim_nhds_subcover _ fun u _ => Metric.tendsto_nhds.1 (c.tendsto u) _ p
  filter_upwards [t.eventually_all.2 fun u _ => (h u).eventually_const_lt (sub_lt_self _ p)] with x k u m
  obtain ⟨z, m, near : dist (B u) (B z) < ε / 3⟩ := mem_iUnion₂.1 (cover m)
  linarith [k z m, dist_triangle (B u) (B z) Y, dist_triangle_left (val x.2 (B z)) (val x.2 Y) (val x.2 (B u)), (val x.2).dist_le (B u) (B z)]

theorem exists_near_one {B : Z → L.Sub ι} (c : Continuous B) (i : Function.Injective B) {V : Set Z} (n : V ∈ 𝓝 1) :
    ∃ δ > 0, ∀ g, Z.pos g = 0 → dist (B g) (B 1) < δ → g ∈ V := by
  obtain ⟨δ, d, h⟩ := (Z.isCompact_ker.diff (isOpen_interior (s := V))).exists_forall_le' (c.dist (continuous_const (y := B 1))).continuousOn
    fun g m => dist_pos.2 (i.ne fun e => m.2 (e ▸ mem_interior_iff_mem_nhds.2 n))
  exact ⟨δ, d, fun g p l => interior_subset (by_contra fun n => (h g ⟨p, n⟩).not_gt l)⟩

end GaussianFoundations.Integers
end
end

-- Integers/Periods.lean
section
noncomputable section
namespace GaussianFoundations.Integers
open Lin.Sub Filter Topology Galois Places MeasureTheory Set

class ThetaPeriods : Prop where
  unramified {L : Lin} [World L] [Sheaves L] [Places L] [HasCopies L] (Θ : Theta L) : Unramified Θ.primes Θ.field
  period {L : Lin} [World L] [Sheaves L] [Places L] [HasCopies L] {Θ : Theta L} {Z : Flow} (N : Above Θ Z) : ∀ᶠ x in likely Θ.primes,
    ∀ (ι : Type) [Finite ι] (B : L.Sub ι), Θ.field B → val x.2 (N.act (Z.real (Real.log x.1)) B) = val x.2 B

variable {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Theta L} {ι : Type} [Finite ι] {Z : Flow} {A : L.Sub ι}

theorem Acts.val_mul {F : SubField L} (ρ : Acts Z F) {v u} (h : u ∈ ρ.periods v) (m : F A) (z) : val v (ρ (z * u) A) = val v (ρ z A) := by
  rw [ρ.mul_apply _ _ m, h _ _ (ρ.mem z m)]

namespace Cover
variable [ThetaPeriods] [HasCopies L] (N : Cover Θ Z)

theorem exists_period : ∀ᶠ x in likely Θ.primes, ∃ u ∈ N.act.periods x.2, Z.pos u = Real.log x.1 := (ThetaPeriods.period N.toAbove).mono fun x h => by
  obtain ⟨g, e⟩ := N.galExt.conjugate_point ((SitedFieldEmbedding.id L).toPartialFieldEmb _) _ (point x.2) (point x.2) h
  exact ⟨g.1⁻¹ * Z.real (Real.log x.1), fun ι _ B m => by simpa [m] using e (N.act.mem g.1⁻¹ m), by simp [Z.mem_ker.1 g.2]⟩

variable [Theory]

theorem unramified : Unramified Θ.primes N.field := N.unramified_of (ThetaPeriods.unramified Θ)

theorem dist_period (m : N.field A) {ε : ℝ} (e : 0 < ε) : ∀ᶠ x in likely Θ.primes, ∀ u ∈ N.act.periods x.2, ∀ z, Z.pos (z * u) = 0 →
    dist A (N.act (z * u) A) < dist (val x.2 A) (val x.2 (N.act z A)) + ε :=
  (eventually_forall_dist Z.isCompact_ker (N.act.continuous m) (fun u => N.unramified (N.act.mem u m) m) e).mono fun x h u k z p => by
    simpa only [N.act.val_mul k m, dist_comm] using h _ p

theorem asymptotic (m : N.field A) (i : Function.Injective (N.act · A)) {l : Filter (PrimePlace L)} (le : l ≤ likely Θ.primes) {θ : PrimePlace L → Z}
    (h : Tendsto (fun x : PrimePlace L => dist (val x.2 A) (val x.2 (N.act (θ x)⁻¹ A))) l (𝓝 0)) {V : Set Z} (n : V ∈ 𝓝 1) :
    ∀ᶠ x in l, ∀ u ∈ N.act.periods x.2, Z.pos u = Z.pos (θ x) → (θ x)⁻¹ * u ∈ V := by
  obtain ⟨δ, d, near⟩ := exists_near_one (N.act.continuous m) i n
  filter_upwards [le (N.dist_period m (half_pos d)), h.eventually_lt_const (half_pos d)] with x h k u per pos
  exact near _ (by simp [pos]) (by rw [N.act.one_apply m, dist_comm]; linarith [h u per (θ x)⁻¹ (by simp [pos])])

omit [Theory] in
private theorem exists_cls (m : N.field A) : ∃ θ : PrimePlace L → Z, Measurable θ ∧ (∀ x, Z.pos (θ x) = Real.log x.1) ∧
    Tendsto (fun x : PrimePlace L => dist (val x.2 A) (val x.2 (N.act (θ x)⁻¹ A))) (likely Θ.primes) (𝓝 0) := by
  classical
  obtain ⟨g, dense⟩ := TopologicalSpace.exists_dense_seq Z.ker
  let P (p : Nat.Primes) (v : L.Place) (k : Z.ker) := dist (val v A) (val v (N.act (Z.real (Real.log p) * k)⁻¹ A)) < (Real.log p)⁻¹
  have ex p v : ∃ n, (∃ j, P p v (g j)) → P p v (g n) := by by_cases h : ∃ j, P p v (g j); exacts [h.imp fun _ h _ => h, ⟨0, h.elim⟩]
  refine ⟨fun x => Z.real (Real.log x.1) * g (Nat.find (ex x.1 x.2)), measurable_from_prod_countable_right fun p => ?_, fun x => by simp [Z.mem_ker.1 (g _).2],
    squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ (tendsto_log_prime.comp tendsto_fst_likely).inv_tendsto_atTop⟩
  · have meas n : Measurable (P p · (g n)) := (continuous_dist_val _ _).measurable.lt measurable_const
    exact (measurable_from_nat (f := fun n => Z.real (Real.log p) * g n)).comp
      (measurable_find (ex p) fun n => measurableSet_setOfPred.2 ((Measurable.exists meas).imp (meas n)))
  filter_upwards [N.exists_period] with x ⟨u, per, pos⟩
  refine le_of_lt (Nat.find_spec (ex x.1 x.2) (dense.exists_mem_open (s := {k | P x.1 x.2 k})
    (isOpen_lt (continuous_const.dist ((val _).continuous.comp ((N.act.continuous m).comp (by fun_prop)))) continuous_const) ⟨⟨_, Z.pos_phase u⟩, ?_⟩))
  simpa [P, -mul_inv_rev, ← pos, ← N.act.val_mul per m u⁻¹, m] using log_prime_pos x.1

theorem crosses [CodeSymmetries] (θ : Classes Θ.primes Z) (m : N.field A)
    (near : ∀ V ∈ 𝓝 (1 : Z), ∀ᶠ x in most Θ.primes, ∃ u ∈ N.act.periods x.2, Z.pos u = Real.log x.1 ∧ (θ.cls x)⁻¹ * u ∈ V) : θ.Crosses (N.act · A) := by
  intro ε e
  have p : 0 < ε / 4 := by positivity
  obtain ⟨δ, d, n, n0, κ, _, C, c, norm⟩ := N.exists_norm m p
  obtain ⟨h, h0, cross⟩ := (θ.isCode_of_theta N.toAbove c).crosses (min (δ / 2) (ε / 2)) (by positivity)
  refine ⟨h / n, by positivity, fun z => ?_⟩
  have b := N.act.mem z m
  have good := most_iff.2 ((near _ (Metric.tendsto_nhds.1 (N.act.tendsto_one b) _ p)).and (most_le_likely (N.dist_period b p))) θ.length
  filter_upwards [cross z, good.eventually_le_const (ENNReal.ofReal_pos.2 (half_pos e))] with P h₁ h₂
  refine (measure_mono fun x m' => ?_).trans ((measure_union_le _ _).trans ((add_le_add h₁ h₂).trans ?_))
  swap; · grw [min_le_right, ← ENNReal.ofReal_add (half_pos e).le (half_pos e).le, add_halves]
  by_contra k
  simp only [mem_union, mem_ofPred_eq, m'.1, true_and, not_or, not_lt, not_not] at k
  obtain ⟨l, ⟨u, per, pos, close⟩, defect⟩ := k
  have := Z.exp_pos z; have := weight_pos x.1; have := order_nonneg (Θ.primes.div x.1) x.2
  set a := h / n * Z.exp z * (Real.log x.1 / x.1 * order (Θ.primes.div x.1) x.2) with ha
  obtain ⟨g, g0, l⟩ := norm x.2 z (z * (θ.cls x)⁻¹) a (by positivity) (lt_of_le_of_lt (by rw [ha, thickDist]; apply le_of_eq; congr 1; field_simp)
    ((l.trans (min_le_left ..)).trans_lt (half_lt_self d)))
  obtain ⟨w, hw⟩ := mul_left_surjective z (g * (z * (θ.cls x)⁻¹))
  have w0 : Z.pos (w * u) = 0 := by have := congrArg Z.pos hw; simp [g0, θ.pos_cls] at this; simp [this, pos]
  rw [← hw] at l
  have h₃ := defect u per w w0
  simp only [N.act.apply_apply _ _ m, ← mul_assoc] at h₃ close l
  have h₄ := locDist_le_add x.2 a (N.act z A) (N.act (z * (θ.cls x)⁻¹) A) (N.act z A) (N.act (z * w) A)
  rw [dist_self, ← N.act.dist_mul m m _ _ u] at h₄
  have : ε < locDist x.2 a (N.act z A) (N.act (z * (θ.cls x)⁻¹) A) := m'.2
  linarith [(le_locDist ..).trans l, dist_triangle (N.act (z * (θ.cls x)⁻¹ * u) A) (N.act z A) (N.act (z * w * u) A)]

omit [ThetaPeriods] [Sheaves L] [Places L] in
theorem fieldOf_eq (m : N.field A) (i : Function.Injective (N.act · A)) (k : Θ.field ≤ fieldOf (N.act · A)) : fieldOf (N.act · A) = N.field :=
  have le : fieldOf (N.act · A) ≤ N.field := fieldOf_le.2 ⟨N.act.constants_le, fun _ => N.act.mem _ m⟩
  le.antisymm <| by
    refine fun ι _ X x => N.facts.intermediate k le x fun g h => ?_
    rw [galExt_apply, i (a₁ := g) (a₂ := 1) (by simpa [m] using h _ _ (fieldOf_self _ 1)), N.act.one_apply x]

end Cover

theorem exists_pos_eventually_le_window_univ [PrimeNumbers] (D : PrimeDivisors L Nat.Primes) {ℓ : ℝ} (l : 0 < ℓ) : ∃ c > 0, ∀ᶠ P in atTop, c ≤ window D ℓ P univ := by
  obtain ⟨c, p, h⟩ := ratPrimes.exists_window (r := ℓ / 3) (by positivity)
  refine ⟨.ofReal c, by simpa, ((Probe.tendsto_real.comp (tendsto_atTop_add_const_right _ (ℓ / 2) tendsto_id)).eventually h).mono fun P ⟨s, near, le⟩ => ?_⟩
  simp only [window_apply, mem_univ, ofPred_true, measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun p _ => (weight_pos p).le]
  simp [Primes.weight, Real.exp_log (prime_pos _)] at le
  refine ENNReal.ofReal_le_ofReal (le.trans (Finset.sum_le_sum_of_subset_of_nonneg (fun p m => ?_) fun p _ _ => (weight_pos p).le))
  have := abs_le.1 (show |Real.log p - (P + ℓ / 2)| ≤ _ from near p m)
  exact mem_primesIn.2 ⟨by linarith, by linarith⟩

theorem Cover.exists_classes [PrimeNumbers] [ThetaPeriods] [Theory] [CodeSymmetries] [HasCopies L] (N : Cover Θ Z) (m : N.field A)
    (i : Function.Injective (N.act · A)) : ∃ θ : Classes Θ.primes Z, θ.givenSet = univ ∧
      ∀ {κ : Type} [Finite κ] {B : L.Sub κ}, N.field B → FiniteHeight (N.act · B) → θ.IsCode (N.act · B) := by
  obtain ⟨θ, meas, pos, lim⟩ := N.exists_cls m
  refine ⟨⟨univ, θ, .univ, meas, pos, 1, exists_pos_eventually_le_window_univ _ one_pos⟩, rfl, fun b f => ⟨N.act.uniformContinuous b, f.auxCondition_of_finiteHeight, N.crosses _ b fun V n => most_le_likely ?_⟩⟩
  filter_upwards [N.exists_period, N.asymptotic m i le_rfl lim n] with x ⟨u, per, e⟩ h using ⟨u, per, e, h u per (e.trans (pos x).symm)⟩

end GaussianFoundations.Integers
end
end

-- Integers/Frobenius.lean
section
noncomputable section
namespace GaussianFoundations.Integers
open Lin.Sub Filter Topology Galois Places MeasureTheory Set Subgroup

class CurveTheory : Prop where
  out {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} (c : Curve L Z) :
    ∃ (_ : MovingDivisors c) (_ : Graphs c) (_ : GraphBoxes c), Fibres c ∧ HasZeros c ∧ RegularDivisors L ∧ PurePlaces c

variable {L L' : Lin} [World L] [World L'] [Sheaves L'] [Places L'] {Θ : Theta L} {Z : Flow} {ι : Type} [Finite ι]

section
variable [PrimeNumbers] (φ : Ext L L') {c : Curve L' .line} (e : ∀ t, c.A t = φ (Θ.A (Flow.line.pos t)))
include e

theorem Theta.lipschitz_curve : Orbits.Lipschitz (π := ratPrimes) (φ.weak.primes Θ.primes) c.A := funext e ▸ (Θ.map φ.weak).lipschitz.family

theorem Theta.likely_period [CurveTheory] : ∀ᶠ x in likely (φ.weak.primes Θ.primes), Flow.line.real (Real.log x.1) ∈ c.stab x.2 := by
  obtain ⟨_, -, -, _, -⟩ := CurveTheory.out c
  exact likely_iff.2 (tendsto_nhds_bot_mono' ((Θ.lipschitz_curve φ e).tendsto_periodic Flow.line.lie 0) fun p =>
    measure_mono fun v => mt fun ⟨_, h⟩ => h.2.2)
end

instance [PrimeNumbers] [ThetaIsCurve] [CurveTheory] : ThetaPeriods := by
  have alg {L L' : Lin} [World L] [World L'] [Sheaves L'] [Places L'] {Θ : Theta L} {φ : Ext L L'} {c : Curve L' .line}
      (e : ∀ t, c.A t = φ (Θ.A (Flow.line.pos t))) (k : ∀ (ι : Type) [Finite ι] (X : L.Sub ι), Neutral X → c.C (φ X)) :
      Θ.field ≤ .preimage φ.toFieldEmbedding ⟨c.Alg, c.closed_alg, fun _ _ => c.alg_perm.2⟩ :=
    fieldOf_le.2 ⟨fun _ _ _ n => c.alg_of_const (k _ _ n), fun t => by have := c.alg_code (Flow.line.real t); rwa [e] at this⟩
  refine ⟨fun Θ ι _ X Y x y => ?_, fun {L _ _ _ _ Θ Z} N => ?_⟩ <;> obtain ⟨L', _, _, _, φ, c, -, -, e, k⟩ := ThetaIsCurve.out Θ HasCopies.swaps
  · refine (tendsto_ext_iff φ.weak).1 (tendsto_order.2 ⟨fun δ l => likely_iff.2 ?_, fun δ l => .of_forall fun _ => ((val _).dist_le ..).trans_lt (by simpa)⟩)
    simp only [not_lt]
    exact (Θ.lipschitz_curve φ e).tendsto_dist (alg e k x) (alg e k y) (by simpa)
  refine likely_iff.2 (tendsto_nhds_bot_mono' (likely_iff.1 (Θ.likely_period φ e)) fun p => ?_)
  have := (N.act.restrict Θ.constants_le N.le fun _ _ u _ => N.apply_mem u).placesOver_periods_le φ.weak Θ.primes p
    (isCompact_singleton (x := Z.real (Real.log p)))
  simp only [mem_singleton_iff, exists_eq_left] at this
  refine this.trans (measure_mono fun v => mt fun h ι _ B m => .trans (congrArg _ ?_) (h _ (alg e k m)))
  let T (u) : PartialFieldEmb ⟨c.Alg, c.closed_alg, fun _ _ => c.alg_perm.2⟩ L' := ⟨c.tr u, fun _ _ _ => c.tr_perm ..⟩
  refine fieldOf_ext (φ.toFieldEmbedding.compPartialFieldEmb (N.act _)) ((T _).comp (φ.toFieldEmbedding.toPartialFieldEmb Θ.field) (alg e k)) N.le le_rfl
    (fun n => (congrArg (φ ·) (N.act.const _ n)).trans (c.tr_const (k _ _ n)).symm) (fun t => show _ = c.tr _ (φ _) from ?_) m
  simpa [e, N.act_theta] using (c.tr_code (Flow.line.real (Real.log p)) (Flow.line.real t)).symm

theorem eventually_prime {Q : Nat.Primes → Prop} (h : ∀ᶠ p in cofinite, Q p) : ∀ᶠ p : ℕ in atTop, ∀ h : p.Prime, Q ⟨p, h⟩ :=
  ((eventually_cofinite.1 h).eventually_all.2 fun p _ => eventually_ne_atTop p.1).mono fun _ k _ => by_contra fun n => k _ n rfl

namespace Realisation
variable [HasCopies L] [Theory] {N : Cover Θ Z} (R : Realisation N L')

theorem exists_mem_stab {v : L'.Place} {t : ℝ} (h : Flow.line.real t ∈ R.base.stab v) : ∃ u ∈ R.curve.stab v, Z.pos u = t := by
  let K : SubField L' := ⟨R.base.Alg, R.base.closed_alg, fun _ _ => R.base.alg_perm.2⟩
  let T (u : Z) : PartialFieldEmb R.field L' := ⟨R.curve.tr u, fun _ _ _ => R.curve.tr_perm ..⟩
  have le : K ≤ R.field := Constants.algebraic_mono fun _ => R.alg_theta _
  have base {ι : Type} [Finite ι] {X : L'.Sub ι} (u) (m : K X) : R.curve.tr u X = R.base.tr (Flow.line.real (Z.pos u)) X :=
    R.base.alg_ext ((R.curve.tr u).restrict le) _ (fun X n => (R.curve.tr_const n).trans (R.base.tr_const n).symm)
      (fun g z => by rw [R.base.tr_perm, R.base.tr_code]; change R.curve.tr _ _ = _; simp [Realisation.base, R.tr_theta]) m
  obtain ⟨H, E, closed, act⟩ := (Theory.out L).compositum (fun _ : Unit => N.galExt) (fun _ => R.ext.toFieldEmbedding.toPartialFieldEmb _) K (fun _ => Integers.rich Θ.constants_le)
    fun _ => (fieldOf_le (F := K.preimage R.ext.toFieldEmbedding)).2 ⟨fun _ _ _ n => R.base.alg_of_const (R.const n), R.base.alg_code⟩
  have : CompactSpace H := isCompact_iff_compactSpace.1 closed.isCompact
  have same (g : H) : R.field ≤ agree (E g) (T (g.1 ())) := by
    obtain ⟨A, a, e⟩ := R.code
    refine R.curve.alg_le (agree _ _).closed (fun _ _ X n => ?_) fun π z => (agree _ _).perm_mem π ?_
    · obtain ⟨m, e⟩ := E.fixed_iff.1 (R.base.alg_of_const n)
      exact ⟨⟨m, R.curve.alg_of_const n⟩, (e g).trans (R.curve.tr_const n).symm⟩
    · have m := N.act.mem z a
      rw [e]; exact ⟨⟨SubField.sup_right (SubField.mem_iSup () ⟨_, m, rfl⟩), R.alg m⟩, (act g () m).trans (R.tr_ext m _).symm⟩
  have sub : K ⊔ ⨆ _ : Unit, (R.ext.toFieldEmbedding.toPartialFieldEmb N.field).range ≤ R.field := sup_le le (iSup_le fun _ => by rintro _ _ _ ⟨X, m, rfl⟩; exact R.alg m)
  obtain ⟨g, e⟩ := E.conjugate_point ((SitedFieldEmbedding.id L').toPartialFieldEmb _) ((T (Z.real t)).restrict sub) (point v) (point v)
    fun _ _ X m => (congrArg (val v ·) ((base _ m).trans (by rw [Z.pos_real]))).trans (h X m)
  refine ⟨(g.1 ()).1⁻¹ * Z.real t, fun _ _ B m => ?_, by simp [Z.mem_ker.1 (g.1 ()).2]⟩
  obtain ⟨⟨m, -⟩, k⟩ := same g (R.curve.alg_tr (g.1 ()).1⁻¹ m)
  have : val v (R.curve.tr _ _) = val v (R.curve.tr _ _) := (e m).trans (congrArg (val v ·) k)
  rwa [Curve.tr_tr, Curve.tr_tr, inv_mul_cancel, Curve.tr_one] at this

variable [Sheaves L] [Places L] [PrimeNumbers] [ThetaIsCurve] [CurveTheory] (lie : Z.Lie)

theorem tendsto_dist_val {X Y : L.Sub ι} (x : N.field X) (y : N.field Y) :
    Tendsto (fun x : PrimePlace L' => dist (val x.2 (R.ext X)) (val x.2 (R.ext Y))) (likely (R.ext.weak.primes Θ.primes)) (𝓝 (dist X Y)) :=
  (tendsto_ext_iff R.ext.weak).2 (N.unramified x y)

include lie

theorem likely_cyclic : ∀ᶠ x in likely (R.ext.weak.primes Θ.primes), ∃ (v : R.curve.Periodic) (k : ℕ), v.place = x.2 ∧ Real.log x.1 = k * Z.pos v.period := by
  obtain ⟨r, r0, small⟩ := Orbits.exists_small lie
  obtain ⟨A, a, e⟩ := R.code
  have s := (Z.isCompact_setOf_pos_mem_Icc (-(2 * r)) (2 * r)).diff (Metric.isOpen_ball (x := 1) (ε := r))
  obtain ⟨δ, d, far⟩ := s.exists_forall_le' (R.curve.continuous.dist (continuous_const (y := R.curve.A 1))).continuousOn
    fun g m => dist_pos.2 (R.curve.injective.ne fun e => m.2 (by simpa [e]))
  filter_upwards [Θ.likely_period R.ext (c := R.base) fun _ => rfl, eventually_forall_dist s R.curve.continuous (Y := R.curve.A 1)
    (fun u => by simpa only [e, Emb.dist_eq] using R.tendsto_dist_val (N.act.mem u a) (N.act.mem 1 a)) d] with x per h
  obtain ⟨u, m, pos⟩ := R.exists_mem_stab per
  have p := log_prime_pos x.1
  obtain ⟨τ, l, k⟩ := Orbits.exists_period (H := R.curve.stab x.2) (by positivity) (Orbits.no_short small le_rfl fun u m l => by_contra fun n => by
    have := h u ⟨abs_le.1 l, n⟩
    rw [← R.curve.mem_stab.1 m _ (R.curve.alg_code 1)] at this
    exact (far u ⟨abs_le.1 l, n⟩).not_gt (by simpa using this)) fun b => by rw [b, Subgroup.mem_bot] at m; simp [← pos, m] at p
  obtain ⟨n, rfl⟩ := mem_zpowers_iff.1 (k ▸ m)
  rw [Z.pos_zpow] at pos
  have t : 0 < Z.pos τ := by linarith
  lift n to ℕ using (Int.cast_pos.1 (pos_of_mul_pos_left (pos ▸ p) t.le)).le
  exact ⟨⟨x.2, τ, t, k⟩, n, rfl, pos.symm⟩

theorem eventually_hasLength : ∀ᶠ p : ℕ in atTop, p.Prime → ∃ (v : L'.Place) (ℓ : ℝ) (k : ℕ), Z.HasLength (R.curve.stab v) ℓ ∧ Real.log p = k * ℓ := by
  refine (eventually_prime (exists_of_likely (R.likely_cyclic lie))).mono fun p h prime => ?_
  obtain ⟨_, v, k, -, e⟩ := h prime
  exact ⟨v.place, _, k, v.stab_eq ▸ Z.hasLength_zpowers v.pos, e⟩

variable [MovingDivisors R.curve] [Graphs R.curve] [GraphBoxes R.curve] (zeros : R.curve.Zeros)
include zeros

theorem likely_periodic : ∀ᶠ x in likely (R.ext.weak.primes Θ.primes), ∃ v : R.curve.Periodic, v.place = x.2 ∧ Z.pos v.period = Real.log x.1 := by
  filter_upwards [R.likely_cyclic lie] with x ⟨v, k, e, l⟩
  obtain ⟨q, prime, h⟩ := zeros.prime (R.curve.place v.place) (show Z.HasLength (R.curve.stab _) _ from v.stab_eq ▸ Z.hasLength_zpowers v.pos)
  have : (x.1.1 : ℝ) = q ^ k := Real.log_injOn_pos (prime_pos x.1) (mem_Ioi.2 (pow_pos (Nat.cast_pos.2 prime.pos) k)) (by rw [l, h, Real.log_pow])
  replace : x.1.1 = q ^ k := mod_cast this
  exact ⟨v, e, by simp [l, (this ▸ x.1.2 : (q ^ k).Prime).eq_one_of_pow]⟩

theorem exists_frobenius : ∃ (p₀ : ℕ) (Fr : ℕ → Z), (∀ p, Z.pos (Fr p) = Real.log p) ∧
    (∀ p : ℕ, p.Prime → p₀ ≤ p → ∃ v : R.curve.Periodic, v.period = Fr p ∧ ∀ v' : R.curve.Periodic, Z.pos v'.period = Real.log p → v' ≈ v) ∧
    (∀ᶠ x in likely Θ.primes, ∃ u ∈ N.act.periods x.2, IsConj (Fr x.1) u) ∧ Zeros.EulerProducts p₀ Fr := by
  obtain ⟨p₀, h⟩ := eventually_atTop.1 (eventually_prime (exists_of_likely (R.likely_periodic lie zeros)))
  have ex (p : ℕ) : ∃ u, Z.pos u = Real.log p ∧ ((∃ v : R.curve.Periodic, Z.pos v.period = Real.log p) → ∃ v : R.curve.Periodic, v.period = u) := by
    by_cases h : ∃ v : R.curve.Periodic, Z.pos v.period = Real.log p
    exacts [h.elim fun v e => ⟨_, e, fun _ => ⟨v, rfl⟩⟩, ⟨_, Z.pos_real _, h.elim⟩]
  choose Fr pos ex using ex
  replace h (p : ℕ) (prime : p.Prime) (l : p₀ ≤ p) := ex p (let ⟨_, v, _, e⟩ := h p l prime; ⟨v, e⟩)
  refine ⟨p₀, Fr, pos, fun p prime l => (h p prime l).imp fun v e => ⟨e, fun v' k => zeros.orbit _ _ (by rw [k, e, pos])⟩, ?_,
    zeros.euler fun p prime l => ⟨pos p, (h p prime l).elim fun v e => ⟨_, e ▸ v.stab_eq⟩⟩⟩
  refine likely_iff.2 (tendsto_nhds_bot_mono' (likely_iff.1 (R.likely_periodic lie zeros)) fun p => ?_)
  refine le_trans (measure_mono fun v => mt fun ⟨u, c, m⟩ => ⟨u, m, isConj_iff.2 (c.elim fun g e => ⟨g, e⟩)⟩) ((N.act.placesOver_periods_le R.ext.weak Θ.primes p
    (isCompact_range (f := fun g : Z.ker => g.1 * Fr p * g.1⁻¹) (by fun_prop))).trans (measure_mono fun _ => mt ?_))
  rintro ⟨v, rfl, e⟩
  obtain ⟨w, k⟩ := ex p ⟨v, e⟩
  obtain ⟨z, s⟩ := zeros.orbit w v (by rw [k, e, pos])
  refine ⟨z⁻¹ * w.period * z, ⟨⟨_, Z.pos_phase z⁻¹⟩, ?_⟩, fun _ _ B m => ?_⟩
  · simp only [Flow.phase_apply, k, mul_assoc]; rw [Z.real_comm]; group
  · rw [Ext.weak_apply, ← R.tr_ext m]
    exact Curve.conj_mem_stab s (w.stab_eq ▸ mem_zpowers _) _ (R.alg m)

end Realisation
end GaussianFoundations.Integers
end
end

-- Integers/AbsoluteGalois/SplitPrimesDetermineCover.lean
section
noncomputable section
namespace GaussianFoundations.Integers.Absolute
open Filter Topology Galois Places MeasureTheory Set
variable {Y Z : Flow} {ε : ℝ}

theorem dist_one_comm (x y : Z) : dist (x * y) 1 = dist (y * x) 1 := by
  rw [← dist_mul_right _ _ x, ← dist_mul_left x (y * x), mul_assoc, mul_one, one_mul]

def phaseOf (a : Y →ₜ* Z) : Y →ₜ* Z := .comp ⟨Z.phase, Z.continuous_phase⟩ a

theorem phaseOf_apply (a : Y →ₜ* Z) (y) : phaseOf a y = Z.real (-Z.pos (a y)) * a y := rfl

theorem eq_one_of_frobenius {p₀ : ℕ} {Fr : ℕ → Y} (euler : Zeros.EulerProducts p₀ Fr) (pos : ∀ p, Y.pos (Fr p) = Real.log p) (α β : Y →ₜ* Z)
    (a0 : ∀ y, Z.pos (α y) = 0) (b0 : ∀ y, Z.pos (β y) = 0)
    (h : ∀ ε > 0, ∃ δ > 0, ∀ᶠ p : Nat.Primes in cofinite, dist (β (Fr p)) 1 < δ → dist (α (Fr p)) 1 < ε) {g} (g0 : Y.pos g = 0) (e : β g = 1) :
    α g = 1 := by
  refine eq_of_forall_dist_le fun ε e0 => ?_
  obtain ⟨δ, d0, h⟩ := h (ε / 3) (by positivity)
  obtain ⟨r, r0, l⟩ := exists_between (show 0 < min (δ / 2) (ε / 3) by positivity)
  rw [lt_min_iff] at l
  let f y := max 0 (r - max |Y.pos y| (max (dist (β y) 1) |dist (α y) 1 - dist (α g) 1|))
  have near {y} (h : f y ≠ 0) : |Y.pos y| < r ∧ dist (β y) 1 < r ∧ |dist (α y) 1 - dist (α g) 1| < r := by simpa [f] using h
  have c : Continuous f := by (have mathRule0 := @GaussianFoundations.Flow.continuous_pos; fun_prop)
  have s : HasCompactSupport f := .of_support_subset_isCompact (Y.isCompact_preimage_pos isCompact_Icc) fun _ h => abs_le.1 (near h).1.le
  have mass : 0 < ∫ y, f y := c.integral_pos_of_hasCompactSupport_nonneg_nonzero s (fun _ => le_max_left ..) (x := g) (by simpa [f, g0, e])
  have big := ((euler.2 f c s fun x y => by simp [f, add_comm, dist_one_comm (α x), dist_one_comm (β x)]).eventually_ne mass.ne').and
    ((tendsto_atTop_add_const_right _ (-r) tendsto_id).eventually (eventually_primesIn h (2 * r)))
  obtain ⟨n, back, ne, h⟩ := (((mapClusterPt_one_atTop_pow (G := Z.ker × Z.ker) (⟨_, a0 (Y.real 1)⟩, ⟨_, b0 (Y.real 1)⟩)).frequently
    (Metric.ball_mem_nhds _ r0)).and_eventually (tendsto_natCast_atTop_atTop.eventually big)).exists
  replace back : dist (α (Y.real 1) ^ n) 1 < r ∧ dist (β (Y.real 1) ^ n) 1 < r := max_lt_iff.1 back
  simp only [← map_pow, ← Y.real_nat_mul, mul_one] at back
  obtain ⟨p, m⟩ : ∃ p : Nat.Primes, f (Fr p * Y.real (-n)) ≠ 0 := by contrapose! ne; simp [ne]
  have tri (γ : Y →ₜ* Z) : |dist (γ (Fr p * Y.real (-n))) 1 - dist (γ (Fr p)) 1| ≤ dist (γ (Y.real n)) 1 :=
    (abs_dist_sub_le ..).trans_eq (by rw [← dist_mul_right _ _ (γ (Y.real n)), dist_comm, ← dist_mul_left (γ (Fr p)) _ 1]; simp [Y.real_neg])
  replace m := near m
  simp only [abs_lt, abs_le, Y.pos_mul, pos, Y.pos_real] at m tri
  have := h p (mem_primesIn.2 ⟨by simp only [id]; linarith, by simp only [id]; linarith⟩) (by linarith [tri β])
  linarith [tri α]

variable {L : Lin} [World L] {Θ : Theta L} {ι : Type} [Finite ι] {A B : Z → L.Sub ι} {Ω : SubField L}

variable (Θ) in
structure Equivariant (A : Z → L.Sub ι) : Prop where
  continuous : Continuous A
  injective : A.Injective
  act {Y : Flow} (M : Above Θ Y) : (∀ z, M.field (A z)) → ∀ w, ∃ u, Z.pos u = Y.pos w ∧ ∀ z, M.act w (A z) = A (z * u)

theorem Equivariant.exists_hom (h : Equivariant Θ A) (M : Above Θ Y) (m : ∀ z, M.field (A z)) :
    ∃ a : Y →ₜ* Z, (∀ w, Z.pos (a w) = Y.pos w) ∧ ∀ w z, M.act w (A z) = A (z * a w) := by
  choose a pos e using h.act M m
  refine ⟨⟨.mk' a fun v w => h.injective (by simpa [e] using M.act.mul_apply v w (m 1)), continuous_iff_continuousAt.2 fun w => ?_⟩, pos, e⟩
  have c : Continuous (A ∘ a) := (M.act.continuous (m 1)).congr (by simp [e])
  exact (Z.isCompact_preimage_pos (isCompact_closedBall (Y.pos w) 1)).tendsto_nhds_of_unique_mapClusterPt
    (mem_of_superset (Y.continuous_pos.tendsto w (Metric.closedBall_mem_nhds _ one_pos)) fun v k => by simpa [pos] using k)
    fun z _ k => h.injective (eq_of_nhds_neBot ((k.continuousAt_comp h.continuous.continuousAt).clusterPt.mono (c.tendsto w)))

theorem noSmallSubgroups_prod {G : Type} [Group G] [TopologicalSpace G] : NoSmallSubgroups G → NoSmallSubgroups (G × G) := fun ⟨V, n, h⟩ =>
  ⟨V ×ˢ V, prod_mem_nhds n n, fun S s => eq_bot_iff.2 fun _ m =>
    Prod.ext ((S.map_eq_bot_iff (f := .fst G G)).1 (h _ (image_subset_iff.2 fun _ m => (s m).1)) m)
      ((S.map_eq_bot_iff (f := .snd G G)).1 (h _ (image_subset_iff.2 fun _ m => (s m).2)) m)⟩

theorem Equivariant.exists_lie [Theory] [PrimeNumbers] [HasCopies L] (h : Equivariant Θ A) (k : Equivariant Θ B) (lie : Z.Lie)
    (gal : IsGaloisExt Θ.field Ω) (m : ∀ z, Ω (A z)) (n : ∀ z, Ω (B z)) :
    ∃ (Y : Flow) (M : Cover Θ Y), Y.Lie ∧ (∀ z, M.field (A z)) ∧ ∀ z, M.field (B z) := by
  obtain ⟨G, _, _, _, _, _, ⟨E⟩⟩ := gal
  obtain ⟨s, d⟩ := TopologicalSpace.exists_dense_seq Z
  obtain ⟨Y, N, -, mem⟩ := exists_cover_mem Θ.cover.toAbove E (X := Sum.elim (A ∘ s) (B ∘ s)) (by simp [m, n])
  replace m z : N.field (A z) := d.induction_on z ((N.field.closed ι).preimage h.continuous) fun i => mem (.inl i)
  replace n z : N.field (B z) := d.induction_on z ((N.field.closed ι).preimage k.continuous) fun i => mem (.inr i)
  obtain ⟨a, pos, ha⟩ := h.exists_hom N.toAbove m
  obtain ⟨b, -, hb⟩ := k.exists_hom N.toAbove n
  let f := a.prod b
  have ker {g} : g ∈ f.toMonoidHom.ker ↔ a g = 1 ∧ b g = 1 := Prod.ext_iff
  obtain ⟨M, mem, -⟩ := N.exists_quotient (Y.toQuotient f.toMonoidHom.ker (isClosed_singleton.preimage f.continuous)
    fun g e => by simp [← pos, ker.1 e])
  refine ⟨_, M, ?_, fun z => mem.2 ⟨m z, fun g e => ?_⟩, fun z => mem.2 ⟨n z, fun g e => ?_⟩⟩
  · exact noSmallSubgroups_of_injective ⟨QuotientGroup.kerLift f.toMonoidHom, (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 f.continuous⟩
      (QuotientGroup.kerLift_injective _) (noSmallSubgroups_prod lie)
  all_goals simp [ha, hb, ker.1 (Flow.toQuotient_eq_one.1 e)]

variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes}

def splitting (D : PrimeDivisors L Nat.Primes) (A : Z → L.Sub ι) (p : Nat.Primes) : ℝ :=
  ∫ v, dist (val v (A (Z.real (-Real.log p)))) (val v (A 1)) ∂placesOver D p

theorem eventually_integral_lt {f : Nat.Primes → L.Place → ℝ} {C : ℝ} {P : Nat.Primes → Prop} (i : ∀ p, Integrable (f p) (placesOver D p))
    (b : ∀ p v, f p v ≤ C) (h : ∀ᶠ x in likely D, P x.1 → f x.1 x.2 ≤ 0) (e : 0 < ε) : ∀ᶠ p in cofinite, P p → ∫ v, f p v ∂placesOver D p < ε := by
  filter_upwards [(((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (likely_iff.1 h)).mul_const C).eventually_lt_const (u := ε) (by simpa)] with p l m
  have s := measurableSet_toMeasurable (placesOver D p) {v | ¬(P p → f p v ≤ 0)}
  refine (integral_mono (i p) ((integrable_const C).indicator s) fun v => le_indicator_apply (fun _ => b p v)
    fun n => not_not.1 (mt (subset_toMeasurable _ _ ·) n) m).trans_lt ?_
  rwa [integral_indicator_const _ s, measureReal_def, measure_toMeasurable]

variable [Theory] [ThetaPeriods] [HasCopies L]

theorem Equivariant.splitting_small (h : Equivariant Θ A) (M : Cover Θ Y) (m : ∀ z, M.field (A z)) {a : Y →ₜ* Z} (pos : ∀ w, Z.pos (a w) = Y.pos w)
    (act : ∀ w z, M.act w (A z) = A (z * a w)) {Fr : ℕ → Y} (log : ∀ p, Y.pos (Fr p) = Real.log p)
    (per : ∀ᶠ x in likely Θ.primes, ∃ u ∈ M.act.periods x.2, IsConj (Fr x.1) u) (e : 0 < ε) :
    (∃ δ > 0, ∀ᶠ p : Nat.Primes in cofinite, dist (phaseOf a (Fr p)) 1 < δ → splitting Θ.primes A p < ε) ∧
      ∃ δ > 0, ∀ᶠ p : Nat.Primes in cofinite, splitting Θ.primes A p < δ → dist (phaseOf a (Fr p)) 1 < ε := by
  let d (p : Nat.Primes) (v : L.Place) := dist (val v (A (Z.real (-Real.log p)))) (val v (A 1))
  have i p : Integrable (d p) (placesOver Θ.primes p) := integrable_dist_val ..
  have s p : ∫ v, d p v ∂placesOver Θ.primes p = splitting Θ.primes A p := rfl
  have key : ∀ᶠ x in likely Θ.primes, ∃ g, Z.pos g = 0 ∧ dist g 1 = dist (phaseOf a (Fr x.1)) 1 ∧ d x.1 x.2 = dist (val x.2 (A g)) (val x.2 (A 1)) := by
    filter_upwards [per] with x ⟨u, per, c⟩
    obtain ⟨w, rfl⟩ := isConj_iff.1 c
    refine ⟨phaseOf a (w * Fr x.1 * w⁻¹), Z.pos_phase _, by rw [map_mul, dist_one_comm, ← map_mul, inv_mul_cancel_left], congrArg (dist · _) ?_⟩
    rw [← per _ _ (m _), act, phaseOf_apply, pos]; simp [log]
  constructor
  · obtain ⟨δ, d0, near⟩ := Metric.continuous_iff.1 h.continuous 1 _ (half_pos e)
    refine ⟨δ, d0, (eventually_integral_lt (f := fun p v => d p v - ε / 2) (P := fun p => dist (phaseOf a (Fr p)) 1 < δ)
      (fun p => (i p).sub (integrable_const _)) (fun _ _ => sub_le_sub_right (Galois.dist_le_card ..) _)
      (key.mono fun x ⟨g, _, r, q⟩ l => ?_) (half_pos e)).mono fun p k l => ?_⟩
    · linarith [near g (r ▸ l), (val x.2).dist_le (A g) (A 1)]
    · have := k l; simp [integral_sub (i p) (integrable_const _), s] at this; linarith
  · obtain ⟨δ, d0, near⟩ := exists_near_one h.continuous h.injective (Metric.ball_mem_nhds _ e)
    have d3 : 0 < δ / 3 := by positivity
    refine ⟨_, d3, (eventually_integral_lt (f := fun p v => 2 * δ / 3 - d p v) (P := fun p => ¬dist (phaseOf a (Fr p)) 1 < ε)
      (fun p => (integrable_const _).sub (i p)) (fun _ _ => sub_le_self _ dist_nonneg) ?_ d3).mono fun p k l => by_contra fun n => ?_⟩
    · filter_upwards [key, eventually_forall_dist Z.isCompact_ker h.continuous (fun u => M.unramified (m u) (m 1)) d3] with x ⟨g, g0, r, q⟩ defect n
      linarith [defect g g0, not_lt.1 (mt (near g g0) (r ▸ n : ¬dist g 1 < ε))]
    · have := k n; simp [integral_sub (integrable_const _) (i p), s] at this; linarith

theorem Equivariant.mem_of_splitting [PrimeNumbers] [HasFrobenius] (h : Equivariant Θ A) (k : Equivariant Θ B) (lie : Z.Lie)
    (gal : IsGaloisExt Θ.field Ω) (m : ∀ z, Ω (A z)) (n : ∀ z, Ω (B z)) (e : splitting Θ.primes A = splitting Θ.primes B) (z) :
    (Θ.field ⊔ fieldOf B) (A z) := by
  obtain ⟨Y, M, lie, m, n⟩ := h.exists_lie k lie gal m n
  obtain ⟨a, pa, ha⟩ := h.exists_hom M.toAbove m
  obtain ⟨b, pb, hb⟩ := k.exists_hom M.toAbove n
  obtain ⟨p₀, Fr, log, per, euler⟩ := HasFrobenius.out M lie
  refine M.facts.intermediate le_sup_left (sup_le M.le (fieldOf_le.2 ⟨M.act.constants_le, n⟩)) (m z) fun g fix => ?_
  have g0 := Y.mem_ker.1 g.2
  have b1 : b g = 1 := k.injective (by simpa [hb] using fix _ _ (SubField.sup_right (fieldOf_self B 1)))
  have := eq_one_of_frobenius euler log (phaseOf a) (phaseOf b) (fun _ => Z.pos_phase _) (fun _ => Z.pos_phase _) (fun ε e0 => by
    obtain ⟨η, p, h⟩ := (h.splitting_small M m pa ha log per e0).2
    obtain ⟨δ, q, k⟩ := (k.splitting_small M n pb hb log per p).1
    exact ⟨δ, q, (h.and k).mono fun _ h l => h.1 (e ▸ h.2 l)⟩) g0 (by simp [phaseOf_apply, b1])
  simp [ha, show a g = 1 by simpa [phaseOf_apply, pa, g0] using this]

end GaussianFoundations.Integers.Absolute
end
end

