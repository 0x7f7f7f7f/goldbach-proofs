import Conjectures.Bsd.PortErStripZeroFree.L059
import Conjectures.Bsd.PortErStripZeroFree.L060
import Conjectures.Bsd.PortErStripZeroFree.L067
import Conjectures.Bsd.PortErStripZeroFree.L069

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- CurveSquare/Convexity/Staircase.lean
section
namespace GaussianFoundations.Rules.Convex
open Filter Topology GaussianFoundations.Flow
variable {L : Lin} [World L] {Z : Flow} {C : Square L Z} {F G : Factor C} {A B P : ℕ → L.Sub Unit} {X Y : L.Sub Unit} {α φ χ ψ : Z → ℝ} {r r' δ : ℝ}

theorem thin_induction (h : IsOpenProfile ψ) (hδ : 0 < δ) (p : (Z → ℝ) → Prop) (zero : p 0)
    (add : ∀ φ β, ∀ z ∈ tsupport ψ, IsProfile φ → Thin δ z β → p φ → p (φ + β)) : p ψ := by
  obtain ⟨t, s, fin, cover⟩ := h.compact.finite_cover_balls hδ
  obtain ⟨c, hc⟩ := h.bdd
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (c / δ))
  rw [max_lt_iff, div_lt_iff₀ hδ] at hn
  rw [← Set.indicator_eq_self.2 ((subset_tsupport ψ).trans cover)]
  clear cover
  induction t, fin using Set.Finite.induction_on with
  | empty => simpa
  | @insert z t _ _ ih =>
    rw [Set.insert_subset_iff] at s
    have m : MeasurableSet (⋃ z ∈ t, Metric.ball z δ) := (isOpen_biUnion fun _ _ => Metric.isOpen_ball).measurableSet
    rw [Set.biUnion_insert]
    generalize ⋃ z ∈ t, Metric.ball z δ = U at *
    obtain ⟨β, thin, e⟩ : ∃ β, Thin δ z β ∧ (n : ℝ) • β = (Metric.ball z δ \ U).indicator ψ := by
      refine ⟨_, ⟨(h.profile.indicator (measurableSet_ball.diff m)).smul (inv_pos.2 hn.1).le, fun σ => ?_, fun k => ?_⟩, smul_inv_smul₀ hn.1.ne' _⟩
      · exact (inv_mul_le_iff₀ hn.1).2 ((Set.indicator_le_self' (fun σ _ => h.1 σ) σ).trans ((hc ⟨σ, rfl⟩).trans hn.2.le))
      · exact le_of_lt (Set.mem_of_indicator_ne_zero (right_ne_zero_of_mul k)).1
    have k (k : ℕ) : p (U.indicator ψ + (k : ℝ) • β) := by
      induction k with
      | zero => simpa using ih s.2
      | succ k ih => simpa [add_smul, add_assoc] using add _ β z s.1 ((h.profile.indicator m).add (thin.1.smul k.cast_nonneg)) thin ih
    rw [Set.union_comm, ← Set.union_sdiff_self, Set.indicator_union_of_disjoint Set.disjoint_sdiff_right, ← e]; exact k n

theorem rk_generic (G : Factor C) (a : C.Alg X) (p : IsProfile χ) (z : Z) :
    ∀ᶠ y in C.generic, ∀ᶠ y' in C.generic, exc X (G.van (C.graph y (Z.shift z χ))) = exc X (G.van (C.graph y' χ)) := by
  filter_upwards [C.distant (.inf (.fixed a) (.moved (G.alg_K (Z.shift z χ)))), G.val_K] with y t v
  filter_upwards [C.distant (.inf (.fixed a) (.moved (G.alg_K χ))), G.val_K] with y' t' v'
  simp only [G.tr_K p, G.tr_K (p.shift z), shift_shift, (v _ (p.shift z)).2, (v' _ p).2] at t t'
  have := Z.isometry_real.isClosedEmbedding.noncompactSpace
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, tendsto_nhds_unique t (t'.comp (Homeomorph.mulLeft z).isClosedEmbedding.tendsto_cocompact)]

theorem van_anti (F : Factor C) (p : IsProfile φ) (q : IsProfile ψ) (l : φ ≤ ψ) : ∀ᶠ y in C.generic, F.van (C.graph y ψ) ≤ F.van (C.graph y φ) :=
  F.val_K.mono fun y v => (v φ p).2 ▸ (v ψ q).2 ▸ (C.val y).mono (v ψ q).1 (v φ p).1 (F.K_anti p q l)

structure Steps (F G : Factor C) (A B P : ℕ → L.Sub Unit) : Prop where
  disjoint : Disjoint F.sites G.sites
  left (i) : C.Alg (A i) ∧ On F.sites (A i)
  right (i) : C.Alg (B i) ∧ On G.sites (B i)
  le (i j) : A i ⊓ B j ≤ P (i + j)

theorem Steps.symm (s : Steps F G A B P) : Steps G F B A P := ⟨s.1.symm, s.3, s.2, fun i j => by rw [inf_comm, add_comm]; exact s.le j i⟩

def Room (F : Factor C) (X : L.Sub Unit) (r : ℝ) : Prop :=
  ∃ J ψ w, IsProfile ψ ∧ w ≤ F.width ∧ r ≤ w - C.degree J - mass ψ ∧ X = F.van J ⊓ F.K ψ ⊓ F.T w

theorem Room.alg (h : Room F X r) : C.Alg X := by obtain ⟨_, _, _, -, -, -, rfl⟩ := h; (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))
theorem Room.on (h : Room F X r) : On F.sites X := by obtain ⟨_, _, _, -, -, -, rfl⟩ := h; (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))
theorem Room.mono (h : Room F X r) (l : r' ≤ r) : Room F X r' := let ⟨J, ψ, w, p, k, m, e⟩ := h; ⟨J, ψ, w, p, k, l.trans m, e⟩

theorem Room.cut (h : Room F X r) (q : IsProfile φ) (l : mass φ ≤ r) :
    ∀ᶠ y in C.generic, Room F (X ⊓ F.van (C.graph y φ)) (r - mass φ) ∧ exc X (F.van (C.graph y φ)) = mass φ / F.width := by
  obtain ⟨J, ψ, w, p, k, m, e⟩ := h
  filter_upwards [F.van_add_graph J] with y a
  have f : X ⊓ F.van (C.graph y φ) = F.van (J + C.graph y φ) ⊓ F.K ψ ⊓ F.T w := by rw [e, a φ q]; ac_rfl
  have d := C.degree_graph y q ▸ map_add C.degree J (C.graph y φ)
  refine ⟨⟨_, ψ, w, p, k, by linarith, f⟩, ?_⟩
  rw [eq_div_iff F.width_pos.ne', mul_comm, excess_eq_rank_sub_rank_inf₂, f, e, mul_sub, F.rk_van_K _ p k, F.rk_van_K _ p k]
  have := mass_nonneg q; grind

variable [C.Wide]

theorem cut (M) (s : Steps F G A B P) (o : IsOpenProfile α) (w : Within χ (Z.adj α)) (hx : Room F X r) (hy : Room G Y r') :
    ∀ᶠ y in C.generic, ∀ᶠ y' in C.generic, letI X' := F.van (C.graph y α); letI Y' := G.van (C.graph y' χ)
      M * exc X X' * exc Y Y' - exc Y Y' * (cost M A X - cost M A (X ⊓ X')) - exc X X' * (cost M B Y - cost M B (Y ⊓ Y')) ≤
        count M P (G.Γ (F.K α)) (X ⊓ Y) - count M P (G.Γ (F.K α)) (X ⊓ X' ⊓ Y) := by
  obtain ⟨δ, hδ, lead⟩ := Factor.leading C (ψ := α) (by simpa using w.adj) o
  have d := s.disjoint; have c := G.const_Γ (F.K α); have := hx.on; have := On.compl hy.on d
  replace lead := @lead F G d
  generalize G.Γ (F.K α) = D at *
  have p := w.1
  clear w
  refine thin_induction o hδ (fun α => ∀ᶠ y in C.generic, ∀ᶠ y' in C.generic, letI X' := F.van (C.graph y α); letI Y' := G.van (C.graph y' χ)
    M * exc X X' * exc Y Y' - exc Y Y' * (cost M A X - cost M A (X ⊓ X')) - exc X X' * (cost M B Y - cost M B (Y ⊓ Y')) ≤
      count M P D (X ⊓ Y) - count M P D (X ⊓ X' ⊓ Y)) ?_ fun φ β z _ q thin ih => ?_
  · filter_upwards [F.val_K] with y v
    simp [← (v 0 .zero).2, excess_eq_zero₂.2 le_top]
  filter_upwards [ih, F.val_K, G.val_K, C.eventually_dom (C.const_alg c), C.val_const c, rk_generic G hy.alg p z,
    eventually_countable_forall.2 fun i => rk_generic G (Class.inf _ hy.alg (s.right i).1) p z,
    van_anti F q (q.add thin.1) (le_add_of_nonneg_right thin.1.1)] with y ih f g _ e r₁ r₂ le
  filter_upwards [ih, r₁, eventually_countable_forall.2 r₂] with y' ih r₁ r₂
  obtain ⟨_, e₁⟩ := f φ q; obtain ⟨_, e₂⟩ := f _ (q.add thin.1); obtain ⟨_, e₃⟩ := g _ (p.shift z)
  replace lead := lead thin q .zero
  rw [G.K_zero, inf_top_eq, zero_add, adj_adj, ← (C.val y).le_iff (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))))] at lead
  simp (disch := (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) only [PHom.map_inf, PHom.map_sup, e, e₁, e₂, e₃] at lead
  have k := (product (S := F.sites) (X := X ⊓ F.van (C.graph y φ)) (X' := F.van (C.graph y (φ + β))) (Y := Y) (Y' := G.van (C.graph y (Z.shift z χ))) M
    (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) this (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) (s.left · |>.2) (fun i => On.compl (s.right i).2 d) s.le).trans
      (le_sub_iff_add_le'.2 (count_add_le (D := D) M P (by order)))
  rw [cost_defect_comparison M B] at k ih ⊢
  simp only [r₁, r₂] at k
  rw [inf_assoc X _ (F.van _), inf_eq_right.2 le] at k
  rw [exc_eq_exc_inf_add_exc (inf_le_of_right_le le)]; linarith

theorem stairs (M k : ℕ) (s : Steps F G A B P) (o : IsOpenProfile α) (a : Z.adj α = α) (w : Within χ α)
    (hx : Room F X ((k + 2) * mass α / 2)) (hy : Room G Y ((k + 1) * mass α / 2)) : ∀ᶠ y in C.generic,
      mass α * (k * M * mass χ - F.width * (cost M A X + cost M A (X ⊓ F.van (C.graph y α))) - 2 * G.width * cost M B Y) ≤
        F.width * G.width * count M P (G.Γ (F.K α)) (X ⊓ Y) := by
  have m := mass_nonneg o.profile; have l := mass_mono w.1 o.profile (w.le o)
  induction k generalizing F G A B X Y with
  | zero =>
    have f := F.width_pos; have g := G.width_pos
    refine .of_forall fun y => (mul_nonpos_of_nonneg_of_nonpos m ?_).trans (mul_nonneg (by positivity) (count_nonneg ..))
    grw [← cost_defect_nonneg₂, ← cost_defect_nonneg₂, ← cost_defect_nonneg₂]; simp
  | succ k ih =>
    have f := F.width_pos; have g := G.width_pos; have := mul_nonneg k.cast_nonneg m
    rw [Nat.cast_succ] at *
    filter_upwards [cut M s o (a.symm ▸ w) hx hy, hx.cut o.profile (by linarith)] with y c ⟨room, e⟩
    obtain ⟨y', ⟨c, le⟩, ⟨-, e'⟩, ih⟩ := ((c.and (van_anti G w.1 o.profile (w.le o))).and
      ((hy.cut w.1 (by linarith)).and (ih s.symm (hy.mono (by linarith)) (room.mono (by linarith))))).exists
    grw [cost_defect_mono₂ M B (inf_le_inf_left Y le)] at ih
    rw [Factor.symm s.1.symm o, a, inf_comm Y (X ⊓ _)] at ih
    rw [e, e'] at c; field_simp at c
    linarith [mul_nonneg (mul_nonneg f.le (sub_nonneg.2 l)) (sub_nonneg.2 (cost_defect_mono₂ M A (inf_le_left : X ⊓ F.van (C.graph y α) ≤ X)))]

end GaussianFoundations.Rules.Convex
end

-- Categories/RescaledCodes/Twists.lean
section
noncomputable section
namespace GaussianFoundations.Cat.LimitCategory
open CategoryTheory Limits MonoidalCategory Filter Topology Function Statement Bridge
variable {C : ℕ → Type} [∀ n, SmallCategory (C n)] [∀ n, Abelian (C n)] [∀ n, MonoidalCategory (C n)] [∀ n, SymmetricCategory (C n)]
  [∀ n, Numbers (C n)] [∀ n, Statement.Rules (C n)] {ξ : ℕ → ℝ} (Λ : LimitCategory C ξ) {P Q : Type} (τ : ∀ n, Twists (C n) P)

theorem exists_twists {V : Q → ℕ → DivisorGroup P} (v : ∀ q n, 0 ≤ V q n) (t : ∀ q, Tendsto (fun n => dd (V q n)) (hyperfilter ℕ) (𝓝 1))
    (d : Pairwise fun q q' => ∀ᶠ n in hyperfilter ℕ, ∀ p, 0 < (V q n).1 p → ¬0 < (V q' n).1 p) :
    ∃ τ' : Twists Λ.D Q, ∀ q, ∀ Δ > 0, Λ.IdealTo (fun n => ideal (τ n) ((Δ * (ξ n).exp) • V q n)) (auxiliaryTransform (τ'.O q Δ)) := by
  have pos q {Δ : ℝ} (h : 0 < Δ) n : 0 ≤ (Δ * (ξ n).exp) • V q n := fun p => mul_nonneg (by positivity) (v q n p)
  have len q {Δ : ℝ} (h : 0 < Δ) : Tendsto (fun n => (Bridge.size Statement.Numbers.degree) (ideal (τ n) ((Δ * (ξ n).exp) • V q n)) / (ξ n).exp) (hyperfilter ℕ) (𝓝 (-Δ * 1)) :=
    ((t q).const_mul _).congr fun n => by rw [(size_ideal _ (pos q h n)).2, map_smul, smul_eq_mul]; field_simp
  have shallow q {Δ : ℝ} (h : 0 < Δ) : Shallow ξ fun n => ideal (τ n) ((Δ * (ξ n).exp) • V q n) :=
    ⟨fun n => (size_ideal _ (pos q h n)).1, _, (len q h).eventually_const_le (sub_one_lt _)⟩
  choose! J j using fun q Δ (h : 0 < Δ) => Λ.exists_idealTo (shallow q h)
  have rk q {Δ} (h : 0 < Δ) : (Bridge.size Statement.Numbers.rank) (J q Δ) = 1 := tendsto_nhds_unique (j q Δ h).tendsto.1 (by simp only [(shallow q h).1, tendsto_const_nhds])
  refine ⟨⟨fun q Δ => auxiliaryTransform.symm (J q Δ), fun q Δ h => ?_, fun q Δ Δ' h h' => auxiliaryTransform.injective ?_, fun {q q' Δ Δ'} n h h' => ?_⟩, by simpa⟩
  · simp [(isQuot_ofSubobject_cokernel _).size rank, (isQuot_ofSubobject_cokernel _).size degree, rk q h, tendsto_nhds_unique (j q Δ h).tendsto.2 (len q h),
      Spectator.unit.rank, Spectator.unit.degree]
  · simp only [ofSubobject_twist, OrderIso.apply_symm_apply]
    refine ((j q Δ h).mul (j q Δ' h')).unique ?_
    simpa only [add_mul, add_smul, ideal_add _ (pos q h _) (pos q h' _)] using! j q _ (add_pos h h')
  rw [← OrderIso.map_sup, map_eq_top_iff]
  refine eq_of_size le_top (rank_one_ideal.trans_le ((rk q h).ge.trans (subobjectRank_mono le_sup_left)))
    (ideal_degree_one.trans_le (ge_of_tendsto ((j q Δ h).sup (shallow q' h') (j q' Δ' h')).tendsto.2 ((d n).mono fun n d => ?_)))
  rw [Pi.sup_apply, ← ideal_inf _ (pos q h n) (pos q' h' n), show _ ⊓ _ = (0 : DivisorGroup P) from le_antisymm (fun p => ?_) (le_inf (pos q h n) (pos q' h' n))]
  · simp [Spectator.unit.degree]
  exact not_lt.1 fun l => d p (pos_of_mul_pos_right (lt_min_iff.1 l).1 (mul_pos h (ξ n).exp_pos).le) (pos_of_mul_pos_right (lt_min_iff.1 l).2 (mul_pos h' (ξ n).exp_pos).le)

variable {Λ τ}

theorem twistsTo_iff {τ'} : Λ.TwistsTo τ τ' ↔ ∀ p, ∀ Δ > 0, Λ.IdealTo (fun n => ideal (τ n) ((Δ * (ξ n).exp) • prime p)) (auxiliaryTransform (τ'.O p Δ)) := by
  refine forall₃_congr fun p Δ h => ?_
  simp only [ideal_prime _ p (mul_pos h (Real.exp_pos _)), img_top, ← auxiliaryTransform.injective.eq_iff, ofSubobject_imageSubobject]
  constructor
  · rintro ⟨E, f, h, e⟩; exact ⟨_, by convert Exactly.mk f (h · |>.1) using 1; exact funext (h · |>.2.symm), (push_im ..).trans e⟩
  · generalize hI : (fun n => auxiliaryTransform ((τ n).O p (Δ * (ξ n).exp))) = I
    rintro ⟨_, ⟨f, m⟩, e⟩; exact ⟨_, f, fun n => ⟨m n, (congrFun hI n).symm⟩, (push_im ..).symm.trans e⟩

variable {F : TameSeq C ξ} {X X' : ∀ n, Subobject (F.obj n)} {Y Y' : Subobject (Λ.lim.obj F)}

variable (Λ X Y) in
structure SubTo : Prop where
  terms (n) : IsSubbundle (X n)
  subbundle : IsSubbundle Y
  lim : Λ.HasSubobjectLimit X Y

theorem IdealTo.tendsto_gap {I J} (i : Λ.IdealTo I J) (r : ∀ n, (Bridge.size Statement.Numbers.rank) (I n) = 1) (h : Λ.SubTo X Y) (h' : Λ.SubTo X' Y') :
    Tendsto (fun n => gap (Bridge.act (I n) ⊤) (auxiliaryTransform (X n)) (auxiliaryTransform (X' n)) / (ξ n).exp) (hyperfilter ℕ) (𝓝 (gap (Bridge.act J ⊤) (auxiliaryTransform Y) (auxiliaryTransform Y'))) := by
  obtain ⟨⟨B, b⟩, B', b'⟩ := And.intro (Λ.exists_best (subbundle_iff.1 h.subbundle)) (Λ.exists_best (subbundle_iff.1 h'.subbundle))
  have sup {B Y S T} (b : Λ.Best (F := F) B Y) (e : Λ.Exactly S T) (l : ∀ n, Bridge.act (I n) ⊤ ≤ S n) : Λ.Exactly (fun n => B n ⊔ S n) (Y ⊔ T) := by
    obtain ⟨E, f, rfl, k⟩ := b.sub
    simpa only [← (k _).2] using e.sup ⟨r, _, i.tendsto.2.eventually_const_le (sub_one_lt _)⟩ l (f ())
  have e := sup b' (i.act .top) fun _ => le_rfl
  rw [gap_eq, sup_assoc]
  refine ((((sup b e fun _ => le_sup_right).tendsto.2.const_mul 2).sub (sup b (i.act .top) fun _ => le_rfl).tendsto.2).sub e.tendsto.2).congr_dist
    (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) (((i.tendsto.2.const_mul (-2)).mul
      ((b.lim.tendsto_dist h.lim.sum).add (b'.lim.tendsto_dist h'.lim.sum))).mono_right (by simp)))
  rw [← mul_div_assoc, ← sub_div, ← sub_div, ← sup_assoc, ← gap_eq, Real.dist_eq, ← sub_div, abs_div, Real.abs_exp, ← mul_div_assoc, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (dist_gap_le (F.2.1 n) (r n) (b.sat n) (subbundle_iff.1 (h.terms n)) (b'.sat n) (subbundle_iff.1 (h'.terms n))) (ξ n).exp_nonneg

theorem TwistsTo.tendsto_distance {τ'} (t : Λ.TwistsTo τ τ') (h : Λ.SubTo X Y) (h' : Λ.SubTo X' Y') (p) {Δ} (d : 0 < Δ) :
    Tendsto (fun n => (τ n).distance p (Δ * (ξ n).exp) (X n) (X' n)) (hyperfilter ℕ) (𝓝 (τ'.distance p Δ Y Y')) := by
  have pos n := mul_pos d (ξ n).exp_pos
  have := (twistsTo_iff.1 t p Δ d).tendsto_gap (fun n => (size_ideal _ fun q => mul_nonneg (pos n).le (Finsupp.single_nonneg.2 zero_le_one q)).1) h h'
  simpa only [distance_eq_gap, ideal_prime _ p (pos _), div_mul_eq_div_div_swap] using this.div_const Δ

end GaussianFoundations.Cat.LimitCategory
end
end

-- Categories/RescaledCodes/HiddenLimitDivisors.lean
section
noncomputable section
namespace GaussianFoundations.Cat
open CategoryTheory Filter Topology Statement Bridge LimitCategory
variable {P Q : Type} {V : Q → ℕ → DivisorGroup P}

theorem Scattered.eventually (h : Scattered V) {good : P → Prop} (most : ∀ᶠ p in cofinite, good p) (q) :
    ∀ᶠ n in hyperfilter ℕ, ∀ p, 0 < (V q n).1 p → good p := hyperfilter_le_cofinite <| eventually_cofinite.2 <|
  ((eventually_cofinite.1 most).biUnion fun p _ => Set.Subsingleton.finite (s := {n | 0 < (V q n).1 p}) fun _ a _ b => (h.once a b).2).subset
    fun n => by simp +contextual [and_comm]

theorem realizes_pull {C : Type} [SmallCategory C] [Abelian C] [MonoidalCategory C] [SymmetricCategory C] [Numbers C] [Statement.Rules C] {L : Lin}
    [World L] {τ : Twists C P} {δ} {W W' : C} {c : Chart L W} (h : Realizes τ δ c) (u : W' ⟶ W) [IsIso u] : Realizes τ δ (c.pull u) := by
  have sat {ι : Type} [Finite ι] {X : SumSubobject W' ι} (s : Sat X ⊤) : Sat (push u X) ⊤ := push_top (ι := ι) u ▸ s.push u
  refine ⟨fun _ => h.bdl _, fun s => by simp [h.ht_eq (sat s)], fun p Δ s t d => (h.distAt_eq p (sat s) (sat t) d).trans ?_⟩
  simp only [gap_eq, ← size_push degree u, push_sup, push_act, push_top]

variable {C : ℕ → Type} [∀ n, SmallCategory (C n)] [∀ n, Abelian (C n)] [∀ n, MonoidalCategory (C n)] [∀ n, SymmetricCategory (C n)]
  [∀ n, Numbers (C n)] [∀ n, Statement.Rules (C n)] {ξ : ℕ → ℝ} (Λ : LimitCategory C ξ) (τ : ∀ n, Twists (C n) P)

variable (V) in
structure Hidden where
  L : Lin
  [world : World L]
  K : Completion Λ.D L
  τ' : Twists Λ.D P
  twistsTo : Λ.TwistsTo τ τ'
  δ : PrimeDivisors L P
  realizes (s) {W} (h : Spectator W) : Realizes τ' δ (K.chart s h)
  U : Q → L.Div
  nonneg (q) : 0 ≤ U q
  inf : Pairwise fun q q' => U q ⊓ U q' = 0
  tendsto (q) : Tendsto (fun n => dd (V q n)) (hyperfilter ℕ) (𝓝 (ddeg (U q)))
  distAt_le {F X X' Y Y' q} {t ε : ℝ} (s h) : Λ.SubTo (F := F) X Y → Λ.SubTo X' Y' → 0 < t → 0 < ddeg (U q) →
    (∀ᶠ n in hyperfilter ℕ, ∀ p, 0 < (V q n).1 p → (τ n).distance p (t * (ξ n).exp * (V q n).1 p) (X n) (X' n) ≤ ε) →
      distAt (t • U q) (K.chart s h (auxiliaryTransform Y)) (K.chart s h (auxiliaryTransform Y')) ≤ ε

instance fgx724_1 : FoundationFieldType (@Hidden.world) := @Hidden.world

theorem Scattered.exists_twists (h : Scattered V) {d : Q → ℝ} (lim : ∀ q, Tendsto (fun n => dd (V q n)) (hyperfilter ℕ) (𝓝 (d q))) :
    ∃ τ' : Twists Λ.D (P ⊕ {q // 0 < d q}), (∀ p, ∀ t > 0, Λ.IdealTo (fun n => ideal (τ n) ((t * (ξ n).exp) • prime p)) (auxiliaryTransform (τ'.O (.inl p) t))) ∧
      ∀ q, ∀ t > 0, Λ.IdealTo (fun n => ideal (τ n) ((t * (ξ n).exp) • V q.1 n)) (auxiliaryTransform (τ'.O (.inr q) (t * d q.1))) := by
  let V' : P ⊕ {q // 0 < d q} → ℕ → DivisorGroup P := Sum.elim (fun p _ => prime p) fun q n => (d q)⁻¹ • V q n
  have v : ∀ q n, 0 ≤ V' q n := Sum.forall.2 ⟨fun _ _ => Finsupp.single_nonneg.2 zero_le_one, fun q n p => mul_nonneg (inv_pos.2 q.2).le (h.nonneg q n p)⟩
  have old {p q n} (l : 0 < (V' (.inl p) n).1 q) : q = p := (Finsupp.single_apply_ne_zero.1 l.ne').1
  have new {p q n} (l : 0 < (V' (.inr q) n).1 p) : 0 < (V q n).1 p := pos_of_mul_pos_right l (inv_pos.2 q.2).le
  obtain ⟨τ', j⟩ := Λ.exists_twists τ v (Sum.forall.2 ⟨by simp [V'], fun q => by simpa [V', q.2.ne'] using (lim q).const_mul (d q)⁻¹⟩) <| by
    rintro (p | q) (p' | q') ne
    · exact .of_forall fun n _ a b => ne (by rw [← old a, ← old b])
    · exact (h.eventually (eventually_cofinite_ne p) q').mono fun n k _ a b => k _ (new b) (old a)
    · exact (h.eventually (eventually_cofinite_ne p') q).mono fun n k _ a b => k _ (new a) (old b)
    · exact .of_forall fun n _ a b => ne (congrArg _ (Subtype.ext (h.once (new a) (new b)).1))
  refine ⟨τ', fun p => j (.inl p), fun q t t0 => ?_⟩
  simpa only [V', Sum.elim_inr, smul_smul, mul_right_comm t (d q), mul_inv_cancel_right₀ q.2.ne'] using j (.inr q) _ (mul_pos t0 q.2)

theorem Scattered.exists_hidden (h : Scattered V) (hc : CompletionsExist) : Nonempty (Hidden V Λ τ) := by
  have : ∀ q, ∃ d ∈ Set.Icc 0 1, Tendsto (fun n => dd (V q n)) (hyperfilter ℕ) (𝓝 d) := fun q => isCompact_Icc.ultrafilter_le_nhds' ((hyperfilter ℕ).map _)
    (Ultrafilter.mem_map.2 (univ_mem' fun n => ⟨(divisors P).degree_nonneg _ (h.nonneg q n), h.le_one q n⟩))
  choose d mem lim using this
  obtain ⟨τ', old, new⟩ := h.exists_twists Λ τ lim
  obtain ⟨L, _, K, δ, real⟩ := hc _ _ τ'
  have real s {W} (w : Spectator W) : Realizes τ' δ (K.chart s w) := realizes_pull (real ..) _
  let U q := if l : 0 < d q then d q • δ.div (.inr ⟨q, l⟩) else 0
  have deg q : ddeg (U q) = d q := by obtain l | l := (mem q).1.eq_or_lt' <;> simp [U, l, δ.divisorDegree_div]
  refine ⟨L, K, ⟨(τ'.O <| .inl ·), fun _ => τ'.length _, fun _ => τ'.add _, fun n => τ'.sup (by simpa)⟩, twistsTo_iff.2 old,
    ⟨(δ.div <| .inl ·), fun _ => δ.div_nonneg _, fun _ => δ.divisorDegree_div _, fun n => δ.div_inf (by simpa)⟩,
    fun s _ w => ⟨(real s w).bdl, (real s w).ht_eq, fun _ => (real s w).distAt_eq _⟩, U, fun q => ?_, fun q q' n => ?_, by simpa only [deg],
    fun {F X X' Y Y' q t ε} s w x x' t0 l con => ?_⟩
  · unfold U; split; exacts [smul_nonneg (mem q).1 (δ.div_nonneg _), le_rfl]
  · have pos q p := smul_nonneg (mem q).1 (δ.div_nonneg p)
    dsimp only [U]; split_ifs <;> simp [pos, Probe.smul_inf_smul (mem q).1 (mem q').1, δ.div_inf, n]
  rw [deg] at l
  have Δ := mul_pos t0 l
  have pos n : 0 ≤ (t * (ξ n).exp) • V q n := fun p => mul_nonneg (by positivity) (h.nonneg q n p)
  rw [show U q = _ from dite_eq_left l, smul_smul, (real s w).distAt_eq _ (subbundle_iff.1 x.subbundle) (subbundle_iff.1 x'.subbundle) Δ, div_le_iff₀ Δ]
  refine le_of_tendsto_of_tendsto ((new ⟨q, l⟩ t t0).tendsto_gap (fun n => (size_ideal _ (pos n)).1) x x') (((lim q).const_mul t).const_mul ε) (con.mono fun n con => ?_)
  simp only [div_le_iff₀ (ξ n).exp_pos]
  exact (gap_ideal_le _ (pos n) fun p l => con p (pos_of_mul_pos_right l (by positivity))).trans_eq (by rw [map_smul, smul_eq_mul]; ring)

end GaussianFoundations.Cat
end
end

-- Categories/RescaledCodes/Codes.lean
section
noncomputable section
namespace GaussianFoundations.Cat
open CategoryTheory Filter Topology Statement Bridge LimitCategory
variable {Z : Flow}

section
variable {C P : Type} [SmallCategory C] [Abelian C] [MonoidalCategory C] [SymmetricCategory C] [Numbers C] [Statement.Rules C] {W : C}
  {X X' Y : Subobject W}

theorem dist_chart_ofSubobject {L : Lin} [Ranked L] (c : Chart L W) (X Y) : dist (c (auxiliaryTransform X)) (c (auxiliaryTransform Y)) = distance X Y := by
  simp only [dist_eq_rk, ← c.map_sup, ← c.map_inf, c.rk_eq, distance_eq]

theorem subbundle_eq_iff (x : IsSubbundle X) (y : IsSubbundle Y) : X = Y ↔ distance X Y = 0 := distance_dist X Y ▸
  ⟨fun e => e ▸ dist_self _, fun e => auxiliaryTransform.injective ((subbundle_iff.1 x).eq_of_dist (subbundle_iff.1 y) e)⟩

theorem distance_le_add (τ : Twists C P) (c : IsConstant W) (y : IsSubbundle Y) (x : IsSubbundle X) (x' : IsSubbundle X') (p) {Δ Δ' : ℝ} (h : 0 < Δ)
    (l : Δ ≤ Δ') : τ.distance p Δ Y X' ≤ τ.distance p Δ' Y X + distance X X' := by
  obtain ⟨L, _, δ, n, φ, e⟩ := exists_embeds_of_isConstant τ c
  have v := (Probe.posDiv_prime δ p).smul h
  rw [← e.distAt_eq p y x' h, ← e.distAt_eq p y x (h.trans_le l), ← e.dist_eq]
  exact (distAt_triangle v ..).trans (add_le_add (distAt_smul_mono _ _ (δ.div_nonneg p) h l) (distAt_le_dist v ..))

end

namespace Family
variable {F : Family Z} (G : F.RescaledLimit) {π : AnyPrimes Z} {τ : Twists F.C π.P}

variable (F) in
def Homogeneous : Prop := ∀ z z' u, distance (F.A (z * u)) (F.A (z' * u)) = distance (F.A z) (F.A z')

theorem Homogeneous.limit (h : F.Homogeneous) {u : ℕ → Z} {B : Z → Subobject (G.Λ.strict.obj F.copies)} (t : ∀ z, G.Λ.HasSubobjectLimit (fun n => F.A (z * u n)) (B z))
    (z z') : distance (B z) (B z') = distance (F.A z) (F.A z') :=
  tendsto_nhds_unique ((t z).tendsto_distance (t z')) (tendsto_const_nhds.congr fun _ => (h ..).symm)

namespace IsAnyCode
variable (h : F.IsAnyCode π τ)
include h

theorem subTo (z) : G.Λ.SubTo (fun n => F.A (z * Z.real (G.ξ n))) (G.A z) := ⟨fun _ => h.subbundle _, G.subbundle z, G.to_A z⟩

theorem spectator_strict_copies : Spectator (G.Λ.strict.obj F.copies) := ⟨G.constant, G.Λ.rank_strict fun _ => h.rank_one⟩

theorem rank_limit {u : ℕ → Z} {B : Subobject (G.Λ.strict.obj F.copies)} (t : G.Λ.HasSubobjectLimit (fun n => F.A (u n)) B) : rank (B : G.Λ.D) = rank (F.A 1 : F.C) :=
  tendsto_nhds_unique t.tendsto_rank (tendsto_const_nhds.congr fun _ => (h.rank_eq _).symm)

theorem continuous_limit : ∀ ε > 0, ∃ δ > 0, ∀ z z', dist z z' < δ → distance (G.A z) (G.A z') < ε := fun _ e =>
  (h.continuous _ (half_pos e)).imp fun _ d => ⟨d.1, fun z z' l =>
    (le_of_tendsto' ((G.to_A z).tendsto_distance (G.to_A z')) fun _ => (d.2 _ _ (by simpa)).le).trans_lt (half_lt_self e)⟩

theorem height_limit : ∃ c, ∀ z, Statement.height (G.A z) ≤ c * Z.exp z := h.height_le.imp fun _ l z =>
  (G.to_A z).height_le (G.subbundle z) tendsto_const_nhds (.of_forall fun n => (div_le_iff₀ (G.ξ n).exp_pos).2 ((l _).trans_eq (by simp [mul_assoc])))

theorem congruent_limit {τ'} (t : G.Λ.TwistsTo (fun _ => τ) τ') {p u} {d ε : ℝ} (pos : 0 < d)
    (k : ∀ z, τ.distance p (d * Z.exp z * Z.pos (π.cls p)) (F.A (z * u)) (F.A z) ≤ ε) (z) :
    τ'.distance p (d * Z.exp z * Z.pos (π.cls p)) (G.A (z * u)) (G.A z) ≤ ε :=
  le_of_tendsto' (t.tendsto_distance (h.subTo G _) (h.subTo G z) p (mul_pos (mul_pos pos (Z.exp_pos z)) (π.pos_pos p))) fun n =>
    le_of_eq_of_le (congrArg₂ (fun Δ y => τ.distance p Δ (F.A y) _) (by simp; ring) (by simp only [mul_assoc, Z.real_comm])) (k (z * Z.real (G.ξ n)))

theorem exists_low : ∃ c > 0, ∀ t : ℕ → ℝ, Tendsto t (hyperfilter ℕ) atTop → ∀ z, ∃ B : Subobject (G.Λ.strict.obj F.copies),
    G.Λ.SubTo (fun n => F.A (z * Z.real (G.ξ n - t n))) B ∧ Statement.height B ≤ 0 ∧ ∀ z', c ≤ distance B (G.A z') := by
  obtain ⟨⟨C, high⟩, c, c0, low⟩ := And.intro h.height_le h.le_height
  refine ⟨c, c0, fun t far z => ?_⟩
  have small := (Real.tendsto_exp_atTop.comp far).const_div_atTop (C * Z.exp z)
  have le n : Statement.height (F.A (z * Z.real (G.ξ n - t n))) / (G.ξ n).exp ≤ C * Z.exp z / (t n).exp :=
    (div_le_iff₀ (G.ξ n).exp_pos).2 ((high _).trans_eq (by simp [Real.exp_sub]; ring))
  obtain ⟨B, b, lim, l⟩ := G.Λ.exists_to (F := F.copies.tame _) small (.of_forall le)
  refine ⟨B, ⟨fun _ => h.subbundle _, b, lim⟩, l, fun z' => ge_of_tendsto (lim.tendsto_distance (G.to_A z')) ?_⟩
  refine (small.eventually_lt_const (mul_pos c0 (Z.exp_pos z'))).mono fun n k => not_lt.1 fun near => ((le n).trans_lt k).not_ge ?_
  simpa [le_div_iff₀ (G.ξ n).exp_pos, mul_assoc] using low _ _ (h.subbundle _) near

theorem exists_meshes (hc : CompletionsExist) {d : ℝ → ℝ}
    (con : ∀ ε > 0, 0 < d ε ∧ ∀ᶠ p in cofinite, ∀ z, τ.distance p (d ε * Z.exp z * Z.pos (π.cls p)) (F.A (z * π.cls p)) (F.A z) ≤ ε) :
    ∃ a > 0, ∃ (V : (ℤ × ℕ) × Z → _) (H : Hidden V G.Λ fun _ => τ), ∀ s, let A z := H.K.chart s (h.spectator_strict_copies G) (auxiliaryTransform (G.A z))
      ∃ M : FiniteOffsetProbes {s} A, (∀ ε, M.depth ε = d ε * a) ∧ (F.Homogeneous → ∀ i z z', dist (M.Y i z) (M.Y i z') = dist (A z) (A z')) := by
  choose r r0 close using fun m : ℕ => h.continuous _ (Nat.one_div_pos_of_nat (n := m))
  obtain ⟨a, a0, N, t, V, scattered, bounded, far, total, cell⟩ := exists_scattered π r0
  obtain ⟨H⟩ := scattered.exists_hidden G.Λ (fun _ => τ) hc
  obtain ⟨c, c0, low⟩ := h.exists_low G
  choose B lim low apart using fun i => low _ (far i)
  have pos {ε} (e : 0 < ε) := mul_pos (con ε e).1 a0
  refine ⟨a, a0, V, H, fun s => ⟨⟨(d · * a), pos, N, bounded, H.U, H.nonneg, H.inf,
    fun i => tendsto_nhds_unique (tendsto_finsetSum _ fun _ _ => H.tendsto _) (by simp only [total, tendsto_const_nhds]),
    fun i z => H.K.chart s (h.spectator_strict_copies G) (auxiliaryTransform (B i z)), fun i z => neutral_iff_le.2 ⟨H.K.chart_mem_bdl .., ?_⟩, fun _ _ => H.K.on_chart .., fun i z z' => ?_,
    ⟨c, c0, fun i z z' => by rw [dist_comm, dist_chart_ofSubobject]; exact apart ..⟩, fun {ε q} e l z => ?_⟩, fun _ => rfl, fun k i z z' => ?_⟩⟩
  · rw [H.K.ht_chart _ _ (subbundle_iff.1 (lim i z).subbundle), size_ofSubobject]; exact low i z
  · simp only [Chart.rk_eq, size_ofSubobject, h.rank_limit G (lim i z).lim, h.rank_limit G (G.to_A z')]
  · refine H.distAt_le _ _ (h.subTo G z) (lim ..) (mul_pos (pos e) (Z.exp_pos z)) l ((scattered.eventually (con ε e).2 q).mono fun n good p l => ?_)
    have := (con ε e).1; have := Z.exp_pos z
    have good := good p l (z * Z.real (G.ξ n) / π.cls p)
    rw [div_mul_cancel] at good
    refine (distance_le_add τ F.constant (h.subbundle _) (h.subbundle _) (h.subbundle _) p (by positivity) ?_).trans (add_le_add good (close _ _ _ ?_).le)
    · have := mul_le_mul_of_nonneg_left (cell q n p l).1 (show 0 ≤ d ε * Z.exp z * (G.ξ n).exp by positivity)
      simp only [div_eq_mul_inv, Z.exp_mul, Z.exp_inv, Z.exp_real] at this ⊢; linarith
    · refine lt_of_eq_of_lt ?_ (cell q n p l).2
      rw [← dist_mul_right _ q.2 (Z.real (G.ξ n - t q.1 n)), mul_assoc _ (Z.real _), ← Z.real_add, add_sub_cancel, div_eq_mul_inv, mul_assoc, mul_assoc,
        dist_mul_left, Z.real_comm]
  · simp only [dist_chart_ofSubobject, k.limit G (lim i · |>.lim), k.limit G G.to_A]

theorem linear {L : Lin} [World L] (K : Completion G.Λ.D L) {s w} (M : FiniteOffsetProbes {s} fun z => K.chart s w (auxiliaryTransform (G.A z))) :
    RiemannRochFamily.Family.Linear ⟨L, fun z => K.chart s w (auxiliaryTransform (G.A z))⟩ := by
  refine M.linear (Set.countable_singleton s) (fun _ => K.on_chart ..) (fun _ => K.chart_mem_bdl ..) (Metric.uniformContinuous_iff.2 ?_) ?_
  · simpa only [dist_chart_ofSubobject] using h.continuous_limit G
  · exact (h.height_limit G).imp fun _ l z => by rw [K.ht_chart _ _ (subbundle_iff.1 (G.subbundle z)), size_ofSubobject]; exact l z

end IsAnyCode
end Family
end GaussianFoundations.Cat
end
end

-- Categories/FirstLimit/VaryingDiagonalArgument.lean
section
noncomputable section
namespace GaussianFoundations.Cat
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Filter Topology Statement Bridge
variable {κ : Type} [Finite κ] {x r r' c c' δ δ' : ℝ}

section
variable {C : Type} [SmallCategory C] [Abelian C] [MonoidalCategory C] [SymmetricCategory C] [Numbers C] [Statement.Rules C] {Q Q' W : C} {R : SumSubobject W κ}

def HasNearbySubobjectOfBoundedHeight (R : SumSubobject W κ) (x r c δ : ℝ) : Prop := ∃ Q : C, IsBundle Q ∧ dist (rank Q) 1 < δ ∧ (h₀ Q 0 + h₁ Q 0) / x.exp < δ ∧
  ∃ X, dist X (up Q R) < r + δ ∧ -(Bridge.size Statement.Numbers.degree) X / x.exp < c + δ

theorem HasNearbySubobjectOfBoundedHeight.mono (h : HasNearbySubobjectOfBoundedHeight R x r c δ) (l : δ ≤ δ') (hr : r + δ ≤ r' + δ') (hc : c + δ ≤ c' + δ') : HasNearbySubobjectOfBoundedHeight R x r' c' δ' :=
  let ⟨Q, b, u, v, X, d, g⟩ := h; ⟨Q, b, u.trans_le l, v.trans_le l, X, d.trans_le hr, g.trans_le hc⟩

theorem constant_iff_h₀ (b : IsBundle Q) : IsConstant Q ↔ h₀ Q 0 + h₁ Q 0 = 0 := by
  rw [constant_iff, ← neg_zero, ← h₀_le_iff b]; grind [h₁_eq b 0, h₀_nonneg Q 0, h₁_nonneg Q 0]

theorem HasNearbySubobjectOfBoundedHeight.of_spectator (s : Spectator Q) (p : 0 < δ) {X} (d : dist X (up Q R) < r + δ) (g : -(Bridge.size Statement.Numbers.degree) X < (c + δ) * x.exp) : HasNearbySubobjectOfBoundedHeight R x r c δ :=
  ⟨Q, s.bundle, by simpa [s.rank], by simpa [(constant_iff_h₀ s.bundle).1 s.const], X, d, (div_lt_iff₀ x.exp_pos).2 g⟩

theorem push_whisker_up (u : Q ⟶ Q') [Epi u] (R : SumSubobject W κ) : push (u ▷ W) (up Q R) = up Q' R := by
  obtain ⟨A, f, -, rfl⟩ := exists_im R
  simpa using im_eq_im (u ▷ A) fun i => whisker_exchange u (f i)

variable {L : Lin} [World L] (K : Completion C L) {l : List (Letter C)} (h : l.Nodup) (u : W ⟶ word (factor C) l) [IsIso u]

theorem dist_chart (c : Chart L W) (X Y : SumSubobject W κ) : dist (c X) (c Y) = dist X Y := by
  rw [dist_eq_rk, dist_eq_rank_sup_sub_rank_inf, ← c.rk_eq, ← c.rk_eq, c.map_sup, c.map_inf]

theorem Completion.hasNearbySubobjectOfBoundedHeight_of_dist_le {Y} (b : Bdl Y) (d : dist Y ((K.φ l h).pull u R) ≤ r) (g : ht Y ≤ c * x.exp) (p : 0 < δ) : HasNearbySubobjectOfBoundedHeight R x r c δ := by
  obtain ⟨m, Y', k, d', g'⟩ := K.dense b _ (lt_min p (mul_pos p x.exp_pos))
  obtain ⟨s, n, i, j⟩ := Cocone.exists_union l m
  obtain ⟨_, X, t, rfl⟩ := K.exists_sat (K.has_mono k n j)
  obtain ⟨Q, f, q, _, e⟩ := Cocone.exists_move (U := factor C) (·.2.2) h n i
  refine .of_spectator q p (X := push (inv (Q ◁ u ≫ f)) X) ?_ ?_
  · rw [← dist_chart ((K.φ s n).pull (Q ◁ u ≫ f)), Chart.pull_apply, push_push, IsIso.inv_hom_id, push_id, Chart.pull_apply, ← push_push, ← up_push, e]
    exact (dist_triangle _ Y _).trans_lt (add_comm δ r ▸ add_lt_add_of_lt_of_le (lt_min_iff.1 d').1 d)
  · rw [size_push, ← K.ht_eq s n t]; linarith [min_le_right δ (δ * x.exp)]

theorem Completion.exists_placed (q : Spectator Q) (X : SumSubobject (Q ⊗ W) κ) (R) :
    ∃ m Y, K.Has m Y ∧ dist Y ((K.φ l h).pull u R) = dist X (up Q R) ∧ ht Y ≤ -(Bridge.size Statement.Numbers.degree) X := by
  obtain ⟨s, n⟩ := Infinite.exists_notMem_finset (l.map Prod.fst).toFinset
  have d : ((s, ⟨Q, q⟩) :: l).Nodup := h.cons fun m => n (List.mem_toFinset.2 (List.mem_map_of_mem m))
  refine ⟨_, _, ⟨d, push (Q ◁ u) X, rfl⟩, ?_, by simpa using K.ht_le _ d (push (Q ◁ u) X)⟩
  rw [Chart.pull_apply, ← K.cons d h, dist_chart, up_push]; exact dist_push_iso (Q ◁ u) ..

end

namespace LimitCategory.SumTo
variable {C : ℕ → Type} [∀ n, SmallCategory (C n)] [∀ n, Abelian (C n)] [∀ n, MonoidalCategory (C n)] [∀ n, SymmetricCategory (C n)]
  [∀ n, Numbers (C n)] [∀ n, Statement.Rules (C n)] {ξ : ℕ → ℝ} {Λ : LimitCategory C ξ} {F : TameSeq C ξ} {R : ∀ n, SumSubobject (F.obj n) κ}
  {Y : SumSubobject (Λ.lim.obj F) κ} (h : Λ.SumTo R Y)
include h

theorem up (Q : TameSeq C ξ) : Λ.SumTo (F := Q ⊗ F) (fun n => up (Q.obj n) (R n)) (Bridge.push (μ Λ.lim Q F) (up _ Y)) :=
  (congrArg _ ((pushHom _).map_reindex ..)).mpr (((Λ.sumTo_top (F := Q)).tensor h).reindex (.punitProd κ))

theorem eventually_hasNearbySubobjectOfBoundedHeight (k : HasNearbySubobjectOfBoundedHeight Y x r c δ) : ∀ᶠ n in hyperfilter ℕ, HasNearbySubobjectOfBoundedHeight (R n) (x + ξ n) r c δ := by
  obtain ⟨M, b, u, v, X, d, g⟩ := k
  obtain ⟨Q, ⟨e⟩⟩ := Λ.exists_iso b
  have q := im_epi e.hom ▸ isQuot_im (ev_unit_inj e.hom)
  rw [← adds_iso rank e.hom] at u
  rw [← q.h₀_eq (isQuot_top M) (sat_bot b _), ← q.h₁_eq (isQuot_top M) (sat_bot b _)] at v
  rw [← dist_push_iso (e.inv ▷ _), push_whisker_up, ← dist_push_iso (μ Λ.lim Q F)] at d
  obtain ⟨X', s, -, d', g'⟩ := exists_saturation (Bridge.push (μ Λ.lim Q F) (Bridge.push (e.inv ▷ _) X))
  obtain ⟨Z, z⟩ := Λ.exists_best s
  filter_upwards [((Λ.tendsto_rank_obj Q).dist tendsto_const_nhds).eventually_lt_const u,
    (((Λ.tendsto_h₀ Q 0).add (Λ.tendsto_h₁ Q 0)).div_const _).eventually_lt_const v,
    (z.lim.tendsto_dist (h.up Q)).eventually_lt_const ((dist_triangle_left ..).trans_lt (by rw [d', zero_add]; exact d)),
    (z.tendsto_rescaled_degree.neg.div_const x.exp).eventually_lt_const (lt_of_le_of_lt (by gcongr; simpa only [size_push] using g') g)] with n u v d g
  rw [add_comm x, HasNearbySubobjectOfBoundedHeight, Real.exp_add]
  exact ⟨_, Q.2.1 n, u, by simpa [← add_div, div_div] using v, Z n, d, by simpa [neg_div, div_div] using g⟩

theorem exists_spectator (k : ∀ δ > 0, ∀ᶠ n in hyperfilter ℕ, HasNearbySubobjectOfBoundedHeight (R n) (x + ξ n) r c δ) :
    ∃ Q X, Spectator Q ∧ dist X (Bridge.up Q Y) ≤ r ∧ -(Bridge.size Statement.Numbers.degree) X ≤ c * x.exp := by
  have _ n : Nonempty (Σ Q : {Q : C n // IsBundle Q}, SumSubobject (Q.1 ⊗ F.obj n) κ) := ⟨⟨_, Rules.bundle_unit⟩, ⊤⟩
  obtain ⟨δ, -, t, k⟩ := exists_slow_pos k
  obtain ⟨q, k⟩ := (skolem (P := fun n (q : Σ Q : {Q : C n // IsBundle Q}, SumSubobject (Q.1 ⊗ F.obj n) κ) => dist (rank q.1.1) 1 ≤ δ n ∧
      (h₀ q.1.1 0 + h₁ q.1.1 0) / (ξ n).exp ≤ δ n * x.exp ∧ dist q.2 (Bridge.up _ (R n)) ≤ r + δ n ∧ -((c + δ n) * x.exp) ≤ (Bridge.size Statement.Numbers.degree) q.2 / (ξ n).exp)).1 <|
      k.mono fun n ⟨Q, b, u, v, X, d, g⟩ => by
        rw [add_comm x, Real.exp_add, ← div_div, div_lt_iff₀ x.exp_pos] at v g
        exact ⟨⟨⟨Q, b⟩, X⟩, u.le, v.le, d.le, by simpa [neg_le, neg_div] using g.le⟩
  simp only [eventually_and] at k
  obtain ⟨u, v, d, g⟩ := k
  replace u := tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => dist_nonneg) u t)
  replace v := squeeze_zero' (.of_forall fun n => div_nonneg (add_nonneg (h₀_nonneg ..) (h₁_nonneg ..)) (ξ n).exp_nonneg) v (by simpa using t.mul_const _)
  let Q : TameSeq C ξ := ⟨fun n => (q n).1, fun n => (q n).1.2, ⟨_, u.eventually_le_const one_lt_two⟩,
    fun δ p => ⟨0, by simpa [div_le_iff₀, Real.exp_pos] using v.eventually_le_const p⟩⟩
  obtain ⟨X, -, k, l⟩ := Λ.exists_lim (F := Q ⊗ F) (X := fun n => (q n).2) (.of_tendsto ((t.const_add c).mul_const _).neg g)
  refine ⟨Λ.lim.obj Q, Bridge.push (inv (μ Λ.lim Q F)) X, ⟨(constant_iff_h₀ (Λ.bundle Q)).2 ?_, tendsto_nhds_unique (Λ.tendsto_rank_obj Q) u⟩, ?_, ?_⟩
  · exact tendsto_nhds_unique ((Λ.tendsto_h₀ Q 0).add (Λ.tendsto_h₁ Q 0)) (by simpa [add_div] using v)
  · rw [← dist_push_iso (μ Λ.lim Q F), push_push, IsIso.inv_hom_id, push_id, ← add_zero r]
    exact le_of_tendsto_of_tendsto (k.tendsto_dist (h.up Q)) (t.const_add r) d
  · rw [size_push]; linarith

end LimitCategory.SumTo
end GaussianFoundations.Cat
end
end

-- Categories/FirstLimit/Main.lean
section
noncomputable section
namespace GaussianFoundations.Cat
open CategoryTheory Filter Topology Statement Bridge
variable {Z : Flow} {F : Family Z} {μ : ℝ}

theorem familiesHaveLimits : FamiliesHaveLimits := fun Z F ξ Λ _ ⟨c, h⟩ z =>
  (Λ.exists_to (F := F.copies.tame ξ) (tendsto_const_nhds (x := c * Z.exp z)) (.of_forall fun n =>
    (div_le_iff₀ (ξ n).exp_pos).2 ((h (z * Z.real (ξ n))).trans_eq (by simp [mul_assoc])))).imp fun _ h => ⟨h.1, h.2.1⟩

theorem limitsAreSaturated : LimitsAreSaturated := fun Z F G L _ K κ _ Y y ε p => by
  obtain ⟨l, _, ⟨h, R, rfl⟩, d⟩ := K.exists_near Y (half_pos p)
  obtain ⟨E, ⟨e⟩⟩ := G.Λ.exists_iso (K.φ l h).spec.bundle
  obtain ⟨R, rfl⟩ : ∃ R', push e.hom R' = R := ⟨push e.inv R, by simp⟩
  obtain ⟨_, t⟩ := G.Λ.exists_sumTo R
  obtain ⟨Q, X, q, r, g⟩ := t.exists_spectator (x := 0) (c := 0) fun _ p =>
    t.eventually_hasNearbySubobjectOfBoundedHeight (K.hasNearbySubobjectOfBoundedHeight_of_dist_le h e.hom y.1 ((dist_comm ..).trans_le d.le) (by simp [y.2]) p)
  obtain ⟨m, Y', k, r', g'⟩ := K.exists_placed h e.hom q X R
  exact ⟨m, Y', k, neutral_iff_le.2 ⟨K.bdl_of_has k, by linarith⟩,
    (dist_triangle ..).trans_lt ((add_lt_add_of_le_of_lt (r'.trans_le r) d).trans_eq (add_halves ε))⟩

def Family.Low (F : Family Z) (μ : ℝ) : Prop :=
  ∀ δ > 0, ∀ s : Finset ℤ, ∃ ξ : ℤ, ∀ x ∈ s, HasNearbySubobjectOfBoundedHeight (auxiliaryTransform (F.A (Z.real (x + ξ)))) (x + ξ) 0 μ δ

theorem Family.isClosed_low (F : Family Z) : IsClosed {μ | F.Low μ} := isClosed_of_closure_subset fun μ h δ p s => by
  obtain ⟨ν, h, d⟩ := Real.mem_closure_iff.1 h _ (half_pos p)
  exact (h _ (half_pos p) s).imp fun ξ h x m => (h x m).mono (by linarith) (by linarith) (by linarith [le_abs_self (ν - μ)])

theorem Family.Low.of_limit {G : F.RescaledLimit} (h : G.family.Low μ) (i : ∀ n, ∃ k : ℤ, k = G.ξ n) : F.Low μ := fun δ p s => by
  obtain ⟨ξ, h⟩ := h δ p s
  obtain ⟨n, h⟩ := (s.eventually_all.2 fun x m => (G.to_A _).sum.eventually_hasNearbySubobjectOfBoundedHeight (h x m)).exists
  obtain ⟨k, e⟩ := i n
  exact ⟨ξ + k, fun x m => by rw [Int.cast_add, e, ← add_assoc, Z.real_add]; exact h x m⟩

theorem Family.Low.exists_limit (h : F.Low μ) (ex : LimitsExist) (sub : ∀ z, IsSubbundle (F.A z)) (b : ∃ c, ∀ z, Statement.height (F.A z) ≤ c * Z.exp z) :
    ∃ G : F.RescaledLimit, (∀ n, ∃ k : ℤ, k = G.ξ n) ∧
      ∀ (L : Lin) [World L] (K : Completion G.family.C L) (s h) (x : ℤ), ht ((K.family s h).A (Z.real x)) ≤ μ * Real.exp x := by
  obtain ⟨ξ, k⟩ := exists_diagonal (I := ℕ) (l := hyperfilter ℕ) (A := fun _ => ℤ)
    (p := fun (c : ℤ × ℕ) _ ξ => HasNearbySubobjectOfBoundedHeight (auxiliaryTransform (F.A (Z.real (c.1 + ξ)))) (c.1 + ξ) 0 μ (1 / (c.2 + 1))) fun s => .of_forall fun _ =>
      (h (1 / ((s.sup Prod.snd : ℕ) + 1)) (by positivity) (s.image Prod.fst)).imp fun ξ h c m =>
        have l := Nat.one_div_le_one_div (α := ℝ) (s.le_sup (f := Prod.snd) m)
        (h _ (s.mem_image_of_mem _ m)).mono l (by linarith) (by linarith)
  obtain ⟨Λ⟩ := ex (fun _ => F.C) (ξ ·)
  choose A s t using familiesHaveLimits Z F _ Λ sub b
  refine ⟨⟨_, Λ, Λ.constant _, A, s, t⟩, fun _ => ⟨_, rfl⟩, fun L _ K s h x => ?_⟩
  obtain ⟨Q, X, q, d, g⟩ := (t (Z.real x)).sum.exists_spectator (x := x) (r := 0) (c := μ) fun δ p =>
    let ⟨j, l⟩ := exists_nat_one_div_lt p; (k (x, j)).mono fun n h => Z.real_add .. ▸ h.mono l.le (by simpa using l.le) (by simpa using l.le)
  obtain ⟨-, Y, -, d', g'⟩ := K.exists_placed (l := [(s, ⟨_, h⟩)]) (by simp) (MonoidalCategory.rightUnitor _).inv q X (auxiliaryTransform (A (Z.real x)))
  exact (congrArg ht (dist_le_zero.1 (d'.trans_le d))).ge.trans (g'.trans g)

theorem rescaledLimitExists_of_limitsExist (ex : LimitsExist) : RescaledLimitExists := fun Z π F τ code => by
  obtain ⟨c, b⟩ := code.height_le
  obtain ⟨μ, ⟨-, low⟩, least⟩ : ∃ μ, IsLeast {μ | 0 ≤ μ ∧ F.Low μ} μ := ⟨_, (isClosed_Ici.inter F.isClosed_low).isLeast_csInf
    ⟨|c|, abs_nonneg c, fun δ p s => ⟨0, fun x _ => .of_spectator .unit p ((dist_self _).trans_lt (by simpa)) (by
      rw [degree_up₂ .unit F.constant.1, size_ofSubobject]
      exact (b _).trans_lt (by rw [Z.exp_real]; gcongr; linarith [le_abs_self c]))⟩⟩ ⟨0, fun _ => And.left⟩⟩
  obtain ⟨G, i, le⟩ := low.exists_limit ex code.subbundle code.height_le
  refine ⟨G, fun L _ K s h γ p => ?_⟩
  specialize le L K s h
  by_contra! bad
  choose! ξ X b near less using bad
  have pos x n (m : |x - ξ n| ≤ n) := (ht_nonneg (b n x m)).trans_lt (less n x m)
  have γ1 : 0 < 1 - γ := pos_of_mul_pos_left (pos (ξ 0) 0 (by simp)) (ht_nonneg (K.chart_mem_bdl s h _))
  have close (x : ℤ) (n : ℕ) (l : |(x : ℝ)| + 1 ≤ n) : |((x + round (ξ n) : ℤ) : ℝ) - ξ n| ≤ n := by push_cast; grind [abs_sub_round (ξ n)]
  have μ0 : 0 < μ := pos_of_mul_pos_left ((pos_of_mul_pos_right (pos _ 1 (close 0 1 (by simp))) γ1.le).trans_le (le _)) (Real.exp_nonneg _)
  suffices G.family.Low ((1 - γ) * μ) by nlinarith [least ⟨by positivity, this.of_limit i⟩]
  intro δ q t
  obtain ⟨n, d, l⟩ := ((tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const (half_pos q)).and
    (t.eventually_all.2 fun x _ => tendsto_natCast_atTop_atTop.eventually_ge_atTop (|(x : ℝ)| + 1))).exists
  refine ⟨round (ξ n), fun x m => ?_⟩
  have m := close x n (l x m)
  rw [← Int.cast_add]
  exact (K.hasNearbySubobjectOfBoundedHeight_of_dist_le (c := (1 - γ) * μ) (l := [(s, ⟨_, h⟩)]) (List.nodup_singleton _) (MonoidalCategory.rightUnitor _).inv (b n _ m) (near n _ m)
    (by grw [less n _ m, le, mul_assoc]) (half_pos q)).mono (by linarith) (by linarith) (by linarith)

end GaussianFoundations.Cat
end
end

-- Motives/Ramps/Properties.lean
section
noncomputable section
namespace GaussianFoundations.Motives.RampLaws
open GaussianFoundations.Flag MeasureTheory Set Places Filter Topology
variable {L : Lin} [World L] [Sheaves L] [Places L]

theorem le_of_limits {f g : ℝ → ℝ} {x y : ℝ} (s : Tendsto f atTop (𝓝 x)) (t : Tendsto g atTop (𝓝 y)) (h : ∀ N, 0 < N → f N ≤ g N) : x ≤ y :=
  le_of_tendsto_of_tendsto s t ((eventually_gt_atTop 0).mono h)

theorem eq_of_limits {f g : ℝ → ℝ} {x y : ℝ} (s : Tendsto f atTop (𝓝 x)) (t : Tendsto g atTop (𝓝 y)) (h : ∀ N, 0 < N → f N = g N) : x = y :=
  tendsto_nhds_unique_of_eventuallyEq s t ((eventually_gt_atTop 0).mono h)

private theorem pair_neutral {v : L.Place} {N a : ℝ} (p : 0 < N) (q : 0 < a) {y z : L.SubspaceFlag} (h : y.In (Neutral ·)) (k : z.In (Neutral ·)) :
    pair (rampFlag v N a y) (hat v N z) = pair y z := by
  obtain ⟨Q, f, m⟩ := factors_red (v := v) (N := N) (S := ∅) (isLat_class Neutral) (by simp) fun _ _ => redAt_inf
  rw [rampFlag, add_comm, f.symm.pair_add_left (m y h) (on_base p q) (m z k), mean_base p q, zero_mul, add_zero]
  exact (isSpec_redMap v N).pair_eq fun s t => redAt_inf (h s) (k t)

private theorem add_apart {v : L.Place} {N a : ℝ} (p : 0 < N) (q : 0 < a) {S} {y z w : L.SubspaceFlag} (h : y.In (On S ·)) (k : z.In (On S ·))
    (o : w.In (On Sᶜ ·)) : d2 (rampFlag v N a (y + w)) (rampFlag v N a (z + w)) = d2 (rampFlag v N a y) (rampFlag v N a z) ∧
      pair (rampFlag v N a (y + w)) (hat v N z) = pair (rampFlag v N a y) (hat v N z) + w.mean * z.mean := by
  obtain ⟨Q, f, m⟩ := factors_hat v N o
  rw [rampFlag_add p q h o, rampFlag_add p q k o, f.d2_add_right (ramp_in_on_of_in_on p q h) (ramp_in_on_of_in_on p q k) m,
    f.pair_add_left (z := hat v N z) (ramp_in_on_of_in_on p q h) m fun t => on_redAt (k t)]; simp

section
variable {v : L.Place} {N a : ℝ} (p : 0 < N)

theorem hat_aut (τ : Aut L) (y : L.SubspaceFlag) : hat v N (τ • y) = (hat v N y).map (Aut.locMap v N τ) := (Aut.map_locMap τ y).symm
theorem hat_perm (g) (y : L.SubspaceFlag) : hat v N (y.map (.ofEmb (perm g))) = (hat v N y).map (permAt v N g) := Flag.ext (by simp)

include p

theorem ramp_aut_smul_eq_map (τ : Aut L) (y : L.SubspaceFlag) : rampFlag v N (unit a) (τ • y) = (rampFlag v N (unit a) y).map (Aut.locMap v N τ) := by
  rw [rampFlag, rampFlag, (Aut.isEmb_locMap v N τ).map_add, hat_aut]; congr 1; exact Flag.ext (by simp [base_apply p (unit_pos a)])

theorem ramp_map_perm_eq_map_permAt (g) (y : L.SubspaceFlag) : rampFlag v N (unit a) (y.map (.ofEmb (perm g))) = (rampFlag v N (unit a) y).map (permAt v N g) := by
  rw [rampFlag, rampFlag, (isEmb_permAt v N g).map_add, hat_perm]; congr 1; exact Flag.ext (by simp [base_apply p (unit_pos a)])

end

theorem ae_abs_sub_le (v : L.Place) (N a) {s t : ℝ} {y z : L.SubspaceFlag} (h : y.LawSupportedIn (Icc s t)) (k : z.LawSupportedIn (Icc s t)) :
    ∀ᵐ x ∂joint (rampFlag v N a y) (rampFlag v N a z), |x.1 - x.2| ≤ t - s := by
  have l {y z : L.SubspaceFlag} (h : y.LawSupportedIn (Icc s t)) (k : z.LawSupportedIn (Icc s t)) : ∀ᵐ x ∂joint (rampFlag v N a y) (rampFlag v N a z), x.1 - x.2 ≤ t - s := by
    have : excess y z (t - s) ≤ 0 := integral_nonpos_of_ae (by filter_upwards [ae_fst y z h, ae_snd y z k] with x a b; dsimp; grind)
    exact ((integral_eq_zero_iff_of_nonneg (fun _ => le_max_right ..) (integrable_excess ..)).1
      (((excess_ramp_ramp_le ..).trans this).antisymm (excess_nonneg ..))).mono fun x e => by dsimp at e; grind
  filter_upwards [l h k, ae_of_ae_map measurable_swap.aemeasurable (joint_swap (rampFlag v N a y) _ ▸ l k h)] with x a b using abs_sub_le_iff.2 ⟨a, b⟩

private theorem sq_le (v : L.Place) (a) {s t : ℝ} {y z : L.SubspaceFlag} (h : y.LawSupportedIn (Icc s t)) (k : z.LawSupportedIn (Icc s t)) :
    rampDist v a y z ^ 2 ≤ (t - s) * rampDist₁ v a y z := by
  (apply le_of_limits; apply Tendsto.pow; exact tendsto_rampDist ..; apply Tendsto.mul; exact tendsto_const_nhds; exact tendsto_rampDist₁ ..; intro N p; beta_reduce)
  rw [d2_sq_eq_integral, dist_def, ← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (((memLp_sub ..).integrable one_le_two).abs.const_mul _) ?_
  filter_upwards [ae_abs_sub_le v N (unit a) h k] with x l
  rw [← sq_abs, sq]; gcongr

private theorem le_reduced {v : L.Place} (r : RegularPlace v) {a b s t : ℝ} {y z : L.SubspaceFlag} (h : y.LawSupportedIn (Icc s t)) (k : z.LawSupportedIn (Icc s t))
    (q : 0 < a) (p : 0 < b) (l : 2 * (t - s) * a ≤ b) : rampDist₁ v a y z ≤ 2 * flagDist v b y z := by
  have w : (t - s) / 2 ≤ b / (4 * a) := by field_simp; linarith
  have i {y : L.SubspaceFlag} (h : y.LawSupportedIn (Icc s t)) := isLattice_ramp_of_lawSupportedIn (B := b / (4 * a)) (y := y.shift (-(s + t) / 2)) v q (by positivity)
    (h.comp _ measurableSet_Icc fun x m => by constructor <;> linarith [m.1, m.2])
  have e := (i h).le_dist (N := b) (i k) (by field_simp; rfl)
  rw [tendsto_nhds_unique (tendsto_rampDist₁ v a y z) (((i h).tendsto_dist (i k)).congr (by simp [unit_eq q])), r.flagDist_eq p, mul_assoc]
  grw [e]; simpa using dist_ramp_ramp_le_dist_hat ..

set_option maxHeartbeats 1800000 in
instance : Distances L where
  measurable_rampDist y z := measurable_limit (fun _ => tendsto_rampDist ..) fun _ p =>
    ((MeasFlag.measFlag_rampFlag p (fun _ => unit_pos _) (measurable_unit.comp measurable_snd) y).integral (.measFlag_rampFlag p (fun _ => unit_pos _) (measurable_unit.comp measurable_snd) z) measurable_fst p (by fun_prop)).sqrt
  rampDist_nonneg v a y z := by (apply le_of_limits; exact tendsto_const_nhds; exact tendsto_rampDist ..; intro N p; beta_reduce); simp
  rampDist_comm v a y z := by (apply eq_of_limits; exact tendsto_rampDist ..; exact tendsto_rampDist ..; intro N p; beta_reduce); exact d2_comm ..
  rampDist_triangle v a x y z := by (apply le_of_limits; exact tendsto_rampDist ..; apply Tendsto.add; exact tendsto_rampDist ..; exact tendsto_rampDist ..; intro N p; beta_reduce); exact d2_triangle ..
  rampDist_four_point v a x x' y y' := by (apply le_of_limits; apply Tendsto.add; apply Tendsto.pow; exact tendsto_rampDist ..; apply Tendsto.pow; exact tendsto_rampDist ..; apply Tendsto.add; apply Tendsto.add; apply Tendsto.pow; exact tendsto_rampDist ..; apply Tendsto.pow; exact tendsto_rampDist ..; apply Tendsto.mul; apply Tendsto.mul; exact tendsto_const_nhds; exact tendsto_rampDist ..; exact tendsto_rampDist ..; intro N p; beta_reduce); exact d2_cross_le ..
  rampDist_le_l2Dist v a y z := by (apply le_of_limits; exact tendsto_rampDist ..; exact tendsto_const_nhds; intro N p; beta_reduce); exact d2_ramp_ramp_le ..
  rampDist_mono v a b y z q l := by (apply le_of_limits; exact tendsto_rampDist ..; exact tendsto_rampDist ..; intro N p; beta_reduce); simp only [unit_eq q, unit_eq (q.trans_le l), ramp_eq_ramp_add_smul_base p q l, d2_add_le]
  rampDist_neutral v a y z h k := by
    (apply eq_of_limits; exact tendsto_rampDist ..; exact tendsto_const_nhds; intro N p; beta_reduce)
    have := (le_of_abs_le (abs_pair_cross_le (rampFlag v N (unit a) y) (rampFlag v N (unit a) z) _ _)).trans
      (mul_le_mul_of_nonneg_left ((isSpec_redMap v N).d2_le y z) (by simp))
    simp only [pair_neutral p (unit_pos a), h, k, pair_self, Flag.pair_comm z y] at this
    nlinarith [d2_ramp_ramp_le v N (unit a) y z, d2_sq y z, d2_nonneg (rampFlag v N (unit a) y) (rampFlag v N (unit a) z)]
  rampDist_zero v a y := by (apply eq_of_limits; exact tendsto_rampDist ..; exact tendsto_const_nhds; intro N p; beta_reduce); simp
  rampDist_smul v a c y z q h := by (apply eq_of_limits; exact tendsto_rampDist ..; apply Tendsto.mul; exact tendsto_const_nhds; exact tendsto_rampDist ..; intro N p; beta_reduce); simp only [unit_eq q, unit_eq (mul_pos h q), ramp_smul_eq_smul_ramp p q h, d2_smul _ _ h.le]
  rampDist_aut v a τ y z := by (apply eq_of_limits; exact tendsto_rampDist ..; exact tendsto_rampDist ..; intro N p; beta_reduce); simp only [ramp_aut_smul_eq_map p, (Aut.isEmb_locMap ..).d2]
  rampDist_perm v a g y z := by (apply eq_of_limits; exact tendsto_rampDist ..; exact tendsto_rampDist ..; intro N p; beta_reduce); simp only [ramp_map_perm_eq_map_permAt p, (isEmb_permAt ..).d2]
  rampDist_add_apart v a S y z w h k o := by (apply eq_of_limits; exact tendsto_rampDist ..; exact tendsto_rampDist ..; intro N p; beta_reduce); exact (add_apart p (unit_pos a) h k o).1
  measurable_rampDist₁ y z := measurable_limit (fun _ => tendsto_rampDist₁ ..) fun _ p =>
    (MeasFlag.measFlag_rampFlag p (fun _ => unit_pos _) (measurable_unit.comp measurable_snd) y).integral (.measFlag_rampFlag p (fun _ => unit_pos _) (measurable_unit.comp measurable_snd) z) measurable_fst p (by fun_prop)
  rampDist₁_nonneg v a y z := by (apply le_of_limits; exact tendsto_const_nhds; exact tendsto_rampDist₁ ..; intro N p; beta_reduce); simp
  rampDist₁_comm v a y z := by (apply eq_of_limits; exact tendsto_rampDist₁ ..; exact tendsto_rampDist₁ ..; intro N p; beta_reduce); exact dist_comm ..
  rampDist₁_triangle v a x y z := by (apply le_of_limits; exact tendsto_rampDist₁ ..; apply Tendsto.add; exact tendsto_rampDist₁ ..; exact tendsto_rampDist₁ ..; intro N p; beta_reduce); exact dist_triangle ..
  rampDist₁_le_dist v a y z := by (apply le_of_limits; exact tendsto_rampDist₁ ..; exact tendsto_const_nhds; intro N p; beta_reduce); exact dist_ramp_ramp_le ..
  rampDist₁_mono v a b y z q l := by (apply le_of_limits; exact tendsto_rampDist₁ ..; exact tendsto_rampDist₁ ..; intro N p; beta_reduce); simp only [unit_eq q, unit_eq (q.trans_le l), ramp_eq_ramp_add_smul_base p q l, dist_add_le]
  rampDist₁_aut v a τ y z := by (apply eq_of_limits; exact tendsto_rampDist₁ ..; exact tendsto_rampDist₁ ..; intro N p; beta_reduce); simp only [ramp_aut_smul_eq_map p, (Aut.isEmb_locMap ..).dist]
  rampDist₁_le v a y z := by (apply le_of_limits; exact tendsto_rampDist₁ ..; exact tendsto_rampDist ..; intro N p; beta_reduce); exact (dist_le_d2 ..).trans (by simp)
  rampDist_sq_le := sq_le
  rampDist₁_le_reduced r _ _ _ _ _ _ := le_reduced r
  rampDist_le_reduced {v} r a b R y z q h l := by
    have p : 0 < b := lt_of_lt_of_le (by positivity) l
    have c : rampDist v a (clip y R) (clip z R) ≤ √(4 * R * flagDist v b y z) := Real.le_sqrt_of_sq_le <| by
      have := le_reduced r (lawSupportedIn_clip₂ y h) (lawSupportedIn_clip₂ z h) q p (by linarith)
      simp only [r.flagDist_eq p, Flag.map_comp] at this ⊢
      nlinarith [sq_le v a (lawSupportedIn_clip₂ y h) (lawSupportedIn_clip₂ z h), dist_truncation_le₃ (R := R) (hat v b y) (hat v b z)]
    refine le_trans ?_ (add_le_add (add_le_add (l2Dist_truncation_le y h) (l2Dist_truncation_le z h)) c)
    (apply le_of_limits; exact tendsto_rampDist ..; apply Tendsto.add; exact tendsto_const_nhds; exact tendsto_rampDist ..; intro N p; beta_reduce)
    grw [d2_triangle _ (rampFlag v N (unit a) (clip y R)), d2_triangle (rampFlag v N (unit a) (clip y R)) (rampFlag v N (unit a) (clip z R)) (rampFlag v N (unit a) z)]
    linarith [d2_ramp_ramp_le v N (unit a) y (clip y R), d2_ramp_ramp_le v N (unit a) (clip z R) z, d2_comm y (clip y R)]
  reduced_le_rampDist₁ {v} r a b y z q p := by
    have l := ge_of_tendsto ((tendsto_rampDist₁ v a y z).comp (tendsto_natCast_atTop_atTop.atTop_mul_const p))
      ((eventually_gt_atTop 0).mono fun n k => dist_ramp_le_dist_ramp_mul (unit_pos a) p k y z)
    have e (y : L.SubspaceFlag) : dist (hat v b y) (rampFlag v b (unit a) y) ≤ b / a / 2 := by
      refine le_trans (by simpa [rampFlag, unit_eq q] using dist_add_le 0 (base v b a) (hat v b y)) (?_ : dist 0 (base v b a) ≤ _)
      rw [dist_comm, dist_def, ← Flag.const_zero, integral_joint_const _ _ _]
      exact (integral_mono_of_nonneg (f := fun x => |x - 0|) (.of_forall fun _ => abs_nonneg _) (integrable_const (b / (2 * a)))
        (Eventually.mono (lawSupportedIn_base (v := v) p q) fun x m => by simpa using abs_le.2 m)).trans_eq (by simp; ring)
    refine (r.flagDist_eq p y z).trans_le ?_
    linarith [dist_triangle4_right (hat v b y) (hat v b z) (rampFlag v b (unit a) y) (rampFlag v b (unit a) z), e y, e z]

private theorem le_pair_hat_add {v : L.Place} {N : ℝ} {z z' : L.SubspaceFlag} (h : z.In (Neutral ·)) (k : z'.In (Neutral ·)) (u : (Loc v N).SubspaceFlag) :
    pair u (hat v N z) + pair u (hat v N z') ≤ pair u (hat v N (z + z')) := by
  unfold hat; rw [(isSpec_redMap v N).scales.map_add fun s t => redAt_inf (h s) (k t)]; exact le_pair_add_right ..

theorem meanOn_base {v : L.Place} {N a : ℝ} (p : 0 < N) (q : 0 < a) (X : L.Sub Unit) : (base v N a).meanOn (redAt v N X) = 0 := by
  simpa using pair_base (v := v) p q (ind X)

theorem integrates_midRampPairing (v : L.Place) (a) (y y' z : L.SubspaceFlag) :
    Integrates (fun t => midRampPairing v a y y' (ind (z t)) - if t ≤ 0 then (y.mean + y'.mean) / 2 else 0) (midRampPairing v a y y' z) := by
  let E c := excess y 0 c + excess 0 y c + (excess y' 0 c + excess 0 y' c)
  let u N := mid (rampFlag v N (unit a) y) (rampFlag v N (unit a) y')
  have e : Integrable fun t => E |t| := by
    have i := ((d2_sq_eq_excess y 0).1.add (d2_sq_eq_excess y' 0).1).integrable_indicator measurableSet_Ioi
    refine (i.add i.comp_neg).congr ((volume.ae_ne 0).mono fun t n => ?_)
    obtain h | h := n.lt_or_gt <;> simp [h, h.le, E, abs_of_pos, abs_of_neg]
  have i (N) := integrates_pair (u N) (hat v N z)
  have b {N} (p : 0 < N) (t) : ‖(u N).meanOn (hat v N z t) - if t ≤ 0 then (u N).mean else 0‖ ≤ (z.meanOn (z t) - if t ≤ 0 then z.mean else 0) + E |t| := by
    have k {X Y : L.Sub Unit} (l : X ≤ Y) : |(u N).meanOn (redAt v N Y) - (u N).meanOn (redAt v N X)| ≤ |t| * (rk Y - rk X) + E |t| := by
      have s (y z y' z') := (meanOn_sub_le _ _ |t| ((redAt v N).mono l)).trans (add_le_add le_rfl ((excess_mid_le ..).trans
        (div_le_div_of_nonneg_right (add_le_add (excess_ramp_ramp_le v N (unit a) y z |t|) (excess_ramp_ramp_le v N (unit a) y' z' |t|)) zero_le_two)))
      have := And.intro (s y 0 y' 0) (s 0 y 0 y')
      simp only [rampFlag_zero, mid_self, meanOn_base p (unit_pos a), Spec.rk_eq] at this
      rw [abs_le]; constructor <;> simp only [E, u] <;>
        linarith [this.1, this.2, excess_nonneg y 0 |t|, excess_nonneg 0 y |t|, excess_nonneg y' 0 |t|, excess_nonneg 0 y' |t|]
    rw [meanOn_apply_eq_mul_rk_add_excess]; split_ifs with h
    · refine le_trans (by simp [abs_sub_comm]) ((k (le_top (a := z t))).trans (add_le_add ?_ le_rfl))
      have := excess_swap z 0 t
      simp [abs_of_nonpos h] at this ⊢; linarith [excess_nonneg 0 z (-t)]
    · exact le_trans (by simp) ((k (bot_le (a := z t))).trans (by simp [abs_of_pos (not_le.1 h)]))
  have l (t) : Tendsto (fun N => (u N).meanOn (hat v N z t) - if t ≤ 0 then (u N).mean else 0) atTop
      (𝓝 (midRampPairing v a y y' (ind (z t)) - if t ≤ 0 then (y.mean + y'.mean) / 2 else 0)) :=
    ((tendsto_midRampPairing ..).sub_const _).congr' ((eventually_gt_atTop 0).mono fun N p => by simp [u, mean_ramp_eq_mean p (unit_pos a)])
  have g := (integrates_pair z z).integrable.add e
  exact ⟨g.mono' (aestronglyMeasurable_of_tendsto_ae atTop (fun N => (i N).integrable.1) (.of_forall l))
    (.of_forall fun t => le_of_tendsto (l t).norm ((eventually_gt_atTop 0).mono fun _ p => b p t)),
    eq_of_limits (tendsto_integral_filter_of_dominated_convergence _ (.of_forall fun N => (i N).integrable.1)
      ((eventually_gt_atTop 0).mono fun _ p => .of_forall (b p)) g (.of_forall l)) (tendsto_midRampPairing ..) fun N _ => (i N).eq⟩

private theorem near_add {v : L.Place} {N a : ℝ} (p : 0 < N) (q : 0 < a) (y R : L.SubspaceFlag) :
    d2 (rampFlag v N a (y + R)) (rampFlag v N a y) ^ 2 ≤ ‖R‖ ^ 2 ∧ ‖R‖ ^ 2 + pair y R ≤ pair (rampFlag v N a (y + R)) (hat v N R) :=
  ⟨by grw [d2_ramp_ramp_le, d2_add_self]; simp, le_of_eq_of_le (by rw [add_comm y, pair_add_self, Flag.pair_comm]) (pair_le_pair_ramp_hat p q ..)⟩

set_option maxHeartbeats 1800000 in
instance : Responses L where
  measurable_rampPairing y z := measurable_limit (fun _ => tendsto_rampPairing ..) fun _ p =>
    (MeasFlag.measFlag_rampFlag p (fun _ => unit_pos _) (measurable_unit.comp measurable_snd) y).integral (.hat z) measurable_fst p (by fun_prop)
  pair_le_rampPairing v a y z := by (apply le_of_limits; exact tendsto_const_nhds; exact tendsto_rampPairing ..; intro N p; beta_reduce); exact pair_le_pair_ramp_hat p (unit_pos a) y z
  rampPairing_anti v a b y z q l := by
    (apply le_of_limits; exact tendsto_rampPairing ..; exact tendsto_rampPairing ..; intro N p; beta_reduce)
    rw [unit_eq q, unit_eq (q.trans_le l), ramp_eq_ramp_add_smul_base p q l]
    refine le_of_eq_of_le ?_ (le_pair_add_left ..)
    simp [pair_smul_left _ _ (sub_nonneg.2 ((one_le_div q).2 l)), pair_base p (q.trans_le l)]
  rampPairing_neutral v a y z h k := by (apply eq_of_limits; exact tendsto_rampPairing ..; exact tendsto_const_nhds; intro N p; beta_reduce); exact pair_neutral p (unit_pos a) h k
  abs_rampPairing_le v a y z := by (apply le_of_limits; apply Tendsto.abs; exact tendsto_rampPairing ..; exact tendsto_const_nhds; intro N p; beta_reduce); simpa using abs_pair_hat_sub p (unit_pos a) (rampFlag v N (unit a) y) z 0
  abs_rampPairing_sub_left v a y y' z := by (apply le_of_limits; apply Tendsto.abs; apply Tendsto.sub; exact tendsto_rampPairing ..; exact tendsto_rampPairing ..; apply Tendsto.mul; exact tendsto_rampDist ..; exact tendsto_const_nhds; intro N p; beta_reduce); exact (Flag.abs_pair_sub_le ..).trans (by simp)
  abs_rampPairing_sub_right v a y z z' := by (apply le_of_limits; apply Tendsto.abs; apply Tendsto.sub; exact tendsto_rampPairing ..; exact tendsto_rampPairing ..; exact tendsto_const_nhds; intro N p; beta_reduce); exact (abs_pair_hat_sub p (unit_pos a) ..).trans (by simp)
  response_four_point v a y y' z z' := by
    (apply le_of_limits; apply Tendsto.abs; apply Tendsto.add; apply Tendsto.sub; apply Tendsto.sub; exact tendsto_rampPairing ..; exact tendsto_rampPairing ..; exact tendsto_rampPairing ..; exact tendsto_rampPairing ..; apply Tendsto.mul; exact tendsto_rampDist ..; exact tendsto_const_nhds; intro N p; beta_reduce); exact (abs_pair_cross_le ..).trans (mul_le_mul_of_nonneg_left ((isSpec_redMap v N).d2_le ..) (by simp))
  le_rampPairing_add v a y z z' h k := by (apply le_of_limits; apply Tendsto.add; exact tendsto_rampPairing ..; exact tendsto_rampPairing ..; exact tendsto_rampPairing ..; intro N p; beta_reduce); exact le_pair_hat_add h k _
  rampPairing_smul_right v a c y z h := by (apply eq_of_limits; exact tendsto_rampPairing ..; apply Tendsto.mul; exact tendsto_const_nhds; exact tendsto_rampPairing ..; intro N p; beta_reduce); simp [pair_smul_right _ _ h]
  rampPairing_smul_left v a c y z q h := by
    (apply eq_of_limits; exact tendsto_rampPairing ..; apply Tendsto.mul; exact tendsto_const_nhds; exact tendsto_rampPairing ..; intro N p; beta_reduce)
    obtain rfl | h := h.eq_or_lt
    · simp [pair_base p (unit_pos a)]
    · simp only [unit_eq q, unit_eq (mul_pos h q), ramp_smul_eq_smul_ramp p q h, pair_smul_left _ _ h.le]
  rampPairing_shift_left v a y z c := by (apply eq_of_limits; exact tendsto_rampPairing ..; apply Tendsto.add; exact tendsto_rampPairing ..; exact tendsto_const_nhds; intro N p; beta_reduce); simp [pair_shift_left]
  rampPairing_shift_right v a y z c := by (apply eq_of_limits; exact tendsto_rampPairing ..; apply Tendsto.add; exact tendsto_rampPairing ..; exact tendsto_const_nhds; intro N p; beta_reduce); simp [pair_shift_right, mean_ramp_eq_mean p (unit_pos a)]
  integrates_rampPairing v a y z := by
    have e (z) : midRampPairing v a y y z = response v a y z := by (apply eq_of_limits; exact tendsto_midRampPairing ..; exact tendsto_rampPairing ..; intro N p; beta_reduce); simp
    simpa [e] using integrates_midRampPairing v a y y z
  rampPairing_aut v a τ y z := by (apply eq_of_limits; exact tendsto_rampPairing ..; exact tendsto_rampPairing ..; intro N p; beta_reduce); rw [ramp_aut_smul_eq_map p, hat_aut, (Aut.isEmb_locMap ..).pair]
  rampPairing_perm v a g y z := by (apply eq_of_limits; exact tendsto_rampPairing ..; exact tendsto_rampPairing ..; intro N p; beta_reduce); rw [ramp_map_perm_eq_map_permAt p, hat_perm, (isEmb_permAt ..).pair]
  rampPairing_add_disjoint_left v a S y z w h k o := by (apply eq_of_limits; exact tendsto_rampPairing ..; apply Tendsto.add; exact tendsto_rampPairing ..; exact tendsto_const_nhds; intro N p; beta_reduce); exact (add_apart p (unit_pos a) h k o).2
  rampPairing_add_disjoint_right v a S y z w h k o := by (apply eq_of_limits; exact tendsto_rampPairing ..; apply Tendsto.add; exact tendsto_rampPairing ..; exact tendsto_const_nhds; intro N p; beta_reduce); rw [pair_add_hat_eq (ramp_in_on_of_in_on p (unit_pos a) h) k o, mean_ramp_eq_mean p (unit_pos a)]
  rampPairing_exchange v a ε y z q e := by
    (apply le_of_limits; exact tendsto_rampPairing ..; apply Tendsto.add; exact tendsto_rampPairing ..; exact tendsto_const_nhds; intro N p; beta_reduce)
    have s := d2_add_sq_le (x := rampFlag v N a y) (y := base v N a) (z := hat v N (ε • z))
    have t := le_of_abs_le (Flag.abs_pair_sub_le (rampFlag v N a y) (rampFlag v N a (ε • z)) (hat v N y))
    rw [← rampFlag, d2_ramp_base_eq_norm, pair_base p q, norm_hat, Flag.norm_smul _ e.le, hat, Flag.map_smul, pair_smul_right _ _ e.le] at s
    generalize d2 (rampFlag v N a y) _ = δ at s t
    rw [ramp_smul_eq_smul_ramp p q e, pair_smul_left _ _ e.le, norm_hat] at t
    rw [unit_eq q, unit_eq (mul_pos e q)]
    exact le_of_mul_le_mul_left (by linarith [pair_le_pair_ramp_hat (v := v) p q y y, pair_self y, sq_nonneg (δ - ‖y‖)]) e
  rampDist_add_le v a y y' R := by
    (apply le_of_limits; exact tendsto_rampDist ..; apply Tendsto.add; apply Tendsto.add; exact tendsto_rampDist ..; apply Tendsto.sqrt; apply Tendsto.mul; exact tendsto_const_nhds; apply Tendsto.sub; exact tendsto_rampPairing ..; exact tendsto_const_nhds; apply Tendsto.sqrt; apply Tendsto.mul; exact tendsto_const_nhds; apply Tendsto.sub; exact tendsto_rampPairing ..; exact tendsto_const_nhds; intro N p; beta_reduce)
    have e (y : L.SubspaceFlag) : d2 (rampFlag v N (unit a) (y + R)) (rampFlag v N (unit a) y + hat v N R) ≤ √(2 * (pair (rampFlag v N (unit a) y) (hat v N R) - pair y R)) :=
      Real.le_sqrt_of_sq_le ((d2_add_sq_le ..).trans (by have := near_add (v := v) p (unit_pos a) y R; rw [norm_hat]; linarith [this.1, this.2]))
    refine (dist_triangle4_right (Sq.mk (rampFlag v N (unit a) (y + R))) ⟨rampFlag v N (unit a) (y' + R)⟩
      ⟨rampFlag v N (unit a) y + hat v N R⟩ ⟨rampFlag v N (unit a) y' + hat v N R⟩).trans ?_
    simp only [Sq.dist_eq]; linarith [e y, e y', d2_add_le (rampFlag v N (unit a) y) (rampFlag v N (unit a) y') (hat v N R)]

set_option maxHeartbeats 1800000 in
instance : Midpoints L where
  measurable_midRampPairing y y' z := measurable_limit (fun _ => tendsto_midRampPairing ..) fun _ p =>
    ((MeasFlag.measFlag_rampFlag p (fun _ => unit_pos _) (measurable_unit.comp measurable_snd) y).mid (.measFlag_rampFlag p (fun _ => unit_pos _) (measurable_unit.comp measurable_snd) y')).integral (.hat z) measurable_fst p (by fun_prop)
  midRampPairing_self v a y z := by (apply eq_of_limits; exact tendsto_midRampPairing ..; exact tendsto_rampPairing ..; intro N p; beta_reduce); simp
  midRampPairing_comm v a y y' z := by (apply eq_of_limits; exact tendsto_midRampPairing ..; exact tendsto_midRampPairing ..; intro N p; beta_reduce); rw [mid_comm]
  le_midRampPairing v a y y' z := by (apply le_of_limits; apply Tendsto.add; exact tendsto_rampPairing ..; exact tendsto_rampPairing ..; apply Tendsto.mul; exact tendsto_const_nhds; exact tendsto_midRampPairing ..; intro N p; beta_reduce); exact (div_le_iff₀' two_pos).1 (le_pair_mid ..)
  abs_midRampPairing_le v a y y' z := by
    (apply le_of_limits; apply Tendsto.abs; exact tendsto_midRampPairing ..; exact tendsto_const_nhds; intro N p; beta_reduce); simpa using (abs_pair_hat_sub p (unit_pos a) _ z 0).trans (mul_le_mul_of_nonneg_right (d2_mid_base v _ y y' N) (by simp))
  abs_midRampPairing_sub_left v a y y' w w' z := by (apply le_of_limits; apply Tendsto.abs; apply Tendsto.sub; exact tendsto_midRampPairing ..; exact tendsto_midRampPairing ..; apply Tendsto.mul; apply Tendsto.div_const; apply Tendsto.add; exact tendsto_rampDist ..; exact tendsto_rampDist ..; exact tendsto_const_nhds; intro N p; beta_reduce); grw [Flag.abs_pair_sub_le, norm_hat, d2_mid_mid_le]; simp
  abs_midRampPairing_sub_right v a y y' z z' := by (apply le_of_limits; apply Tendsto.abs; apply Tendsto.sub; exact tendsto_midRampPairing ..; exact tendsto_midRampPairing ..; exact tendsto_const_nhds; intro N p; beta_reduce); grw [abs_pair_hat_sub p (unit_pos a), d2_mid_base]; simp
  midResponse_four_point v a y y' w w' z z' := by
    (apply le_of_limits; apply Tendsto.abs; apply Tendsto.add; apply Tendsto.sub; apply Tendsto.sub; exact tendsto_midRampPairing ..; exact tendsto_midRampPairing ..; exact tendsto_midRampPairing ..; exact tendsto_midRampPairing ..; apply Tendsto.mul; apply Tendsto.div_const; apply Tendsto.add; exact tendsto_rampDist ..; exact tendsto_rampDist ..; exact tendsto_const_nhds; intro N p; beta_reduce); exact (abs_pair_cross_le ..).trans (mul_le_mul_of_nonneg (d2_mid_mid_le ..) ((isSpec_redMap v N).d2_le ..) (by simp) (by simp))
  le_midRampPairing_add v a y y' z z' h k := by (apply le_of_limits; apply Tendsto.add; exact tendsto_midRampPairing ..; exact tendsto_midRampPairing ..; exact tendsto_midRampPairing ..; intro N p; beta_reduce); exact le_pair_hat_add h k _
  midRampPairing_smul_right v a c y y' z h := by (apply eq_of_limits; exact tendsto_midRampPairing ..; apply Tendsto.mul; exact tendsto_const_nhds; exact tendsto_midRampPairing ..; intro N p; beta_reduce); simp [pair_smul_right _ _ h]
  midRampPairing_shift_right v a y y' z c := by (apply eq_of_limits; exact tendsto_midRampPairing ..; apply Tendsto.add; exact tendsto_midRampPairing ..; exact tendsto_const_nhds; intro N p; beta_reduce); simp [pair_shift_right, mean_ramp_eq_mean p (unit_pos a)]
  midRampPairing_aut v a τ y y' z := by (apply eq_of_limits; exact tendsto_midRampPairing ..; exact tendsto_midRampPairing ..; intro N p; beta_reduce); rw [ramp_aut_smul_eq_map p, ramp_aut_smul_eq_map p, hat_aut, ← (Aut.isEmb_locMap ..).map_mid, (Aut.isEmb_locMap ..).pair]
  midRampPairing_add_disjoint_right v a S y y' z w h h' k o := by
    (apply eq_of_limits; exact tendsto_midRampPairing ..; apply Tendsto.add; exact tendsto_midRampPairing ..; exact tendsto_const_nhds; intro N p; beta_reduce)
    rw [pair_add_hat_eq ((ramp_in_on_of_in_on p (unit_pos a) h).mid (ramp_in_on_of_in_on p (unit_pos a) h') (isLat_class _) (On.closed S _)) k o]
    simp [mean_ramp_eq_mean p (unit_pos a)]
  sq_rampDist_sub_le v a y y' R h k := by
    (apply le_of_limits; apply Tendsto.pow; apply Tendsto.sub; exact tendsto_rampDist ..; exact tendsto_rampDist ..; apply Tendsto.mul; exact tendsto_const_nhds; exact tendsto_midRampPairing ..; intro N p; beta_reduce)
    obtain ⟨s, t⟩ := near_add (v := v) p (unit_pos a) y R
    obtain ⟨s', t'⟩ := near_add (v := v) p (unit_pos a) y' R
    rw [← norm_hat v N] at s t s' t'
    generalize rampFlag v N (unit a) (y + R) = x, rampFlag v N (unit a) (y' + R) = x', rampFlag v N (unit a) y = u, rampFlag v N (unit a) y' = u', hat v N R = r at *
    linarith [d2_mid_mid_sq_le x x' u u', le_pair_mid r x x', le_of_abs_le (Flag.abs_pair_sub_le (mid x x') (mid u u') r),
      sq_nonneg (d2 (mid x x') (mid u u') - ‖r‖)]

end GaussianFoundations.Motives.RampLaws
end
end

-- Motives/Ramps/Sum.lean
section
noncomputable section
namespace GaussianFoundations.Motives.RampLaws
open GaussianFoundations.Flag MeasureTheory Set Places Filter Topology

section
variable {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] (y z : Flag α) {A B : α}

def spread (k : ℝ) : ℝ := excess y 0 k + excess 0 y k

theorem spread_nonneg (k) : 0 ≤ spread y k := add_nonneg (by simp) (by simp)

theorem summable_spread {c : ℝ} (p : 0 < c) : Summable fun k : ℕ => spread y (c * k) :=
  AntitoneOn.summable_of_integrableOn_Ioi_zero (f := fun k => spread y (c * k))
    ((((antitone_excess ..).add (antitone_excess ..)).comp_monotone (monotone_mul_left_of_nonneg p.le)).antitoneOn _)
    ((integrableOn_Ioi_comp_mul_left_iff (spread y) 0 p).2 (by rw [mul_zero]; exact (d2_sq_eq_excess y 0).1)) fun _ _ => spread_nonneg ..

theorem mean_sup_shift (c) : (y ⊔ z.shift c).mean = z.mean + rk (⊤ : α) * c + excess y z c := by
  rw [mean_sup, mean_shift, ← (integrates_excess₂ ..).eq, ← (integrates_excess ..).eq, ← integral_add_right_eq_self _ c]; simp

variable {y z} in
theorem meanOn_sub_mono (h : y ≤ z) (l : A ≤ B) : y.meanOn B - y.meanOn A ≤ z.meanOn B - z.meanOn A := by
  simpa only [(integrates_excess y z 0).unique .zero fun t => by simpa using h t, zero_mul, add_zero] using meanOn_sub_le y z 0 l

end

variable {L : Lin} [World L] [Sheaves L] [Places L] (v : L.Place) (N a c : ℝ) (y z : L.SubspaceFlag) (X : L.Sub Unit) {Z : L.Sub Unit}

def sumFlag : (Loc v N).SubspaceFlag := rampFlag v N (unit a) y ⊔ rampFlag v N (unit a) (z.shift c)

def sumRampPairing : ℝ := limUnder atTop fun N => (sumFlag v N a c y z).meanOn (redAt v N X)

theorem tendsto_sumRampPairing : Tendsto (fun N => (sumFlag v N a c y z).meanOn (redAt v N X)) atTop (𝓝 (sumRampPairing v a c y z X)) := by
  refine tendsto_nhds_limUnder <| exists_limit_of_approx (e := fun R => dist (clip y R) y + dist (clip (z.shift c) R) (z.shift c))
    (g := fun R N => (rampFlag v N (unit a) (clip y R) ⊔ rampFlag v N (unit a) (clip (z.shift c) R)).meanOn (redAt v N X)) (fun R p => ?_) (fun R N _ => ?_)
    (by simpa using (tendsto_dist_clip y).add (tendsto_dist_clip (z.shift c)))
  · have := ((isLattice_ramp_of_lawSupportedIn v (unit_pos a) p (lawSupportedIn_clip₂ y p)).sup (isLattice_ramp_of_lawSupportedIn v (unit_pos a) p (lawSupportedIn_clip₂ (z.shift c) p))).tendsto_meanOn X
    exact ⟨_, this⟩
  · have l (x y x' y' : (Loc v N).SubspaceFlag) : dist (x ⊔ y) (x' ⊔ y') ≤ dist x x' + dist y y' :=
      (integrates_dist (x ⊔ y) _).le ((integrates_dist x x').add (integrates_dist y y')) fun t => dist_sup_sup (x t) (y t) (x' t) (y' t)
    grw [abs_meanOn_sub_le_dist, sumFlag, l, dist_ramp_ramp_le, dist_ramp_ramp_le]

theorem tendsto_meanOn_ramp_response_ind : Tendsto (fun N => (rampFlag v N (unit a) y).meanOn (redAt v N X)) atTop (𝓝 (response v a y (ind X))) := by
  simpa using tendsto_rampPairing v a y (ind X)

@[simp] theorem rampPairing_top : response v a y (ind ⊤) = y.mean := by (apply eq_of_limits; exact tendsto_rampPairing ..; exact tendsto_const_nhds; intro N p; beta_reduce); simp [mean_ramp_eq_mean p (unit_pos a)]

theorem response_ind_le_mul_rk_add_excess : response v a y (ind X) ≤ c * rk X + excess y 0 c := by
  (apply le_of_limits; exact tendsto_rampPairing ..; exact tendsto_const_nhds; intro N p; beta_reduce)
  simpa [meanOn_base p (unit_pos a)] using (meanOn_sub_le _ _ c (bot_le (a := redAt v N X))).trans (add_le_add le_rfl (excess_ramp_ramp_le v N (unit a) y 0 c))

theorem sumRampPairing_self : sumRampPairing v a 0 y y X = response v a y (ind X) := eq_of_limits (tendsto_sumRampPairing ..) (tendsto_meanOn_ramp_response_ind ..) (by simp [sumFlag])
theorem sumRampPairing_bot : sumRampPairing v a c y z ⊥ = 0 := eq_of_limits (tendsto_sumRampPairing ..) tendsto_const_nhds (by simp)

theorem sumRampPairing_top : sumRampPairing v a c y z ⊤ = z.mean + c + rampExcess v a y z c :=
  eq_of_limits (tendsto_sumRampPairing ..) ((tendsto_rampExcess ..).const_add _) fun N p => by simp [sumFlag, mean_sup_shift, mean_ramp_eq_mean p (unit_pos a)]

theorem measurable_sumRampPairing {Ω : Type} [MeasurableSpace Ω] {v : Ω → L.Place} {a c : Ω → ℝ} (h : Measurable v) (k : Measurable a) (l : Measurable c) :
    Measurable fun ω => sumRampPairing (v ω) (a ω) (c ω) y z X := measurable_limit (fun _ => tendsto_sumRampPairing ..) fun N p => by
  simp only [← pair_ind, ← redMap_apply, ← map_ind]
  exact ((MeasFlag.measFlag_rampFlag p (fun _ => unit_pos _) (measurable_unit.comp k) y).sup (.measFlag_rampFlag_shift p (fun _ => unit_pos _) (measurable_unit.comp k) l z)).integral (.hat _) h p (by fun_prop)

variable {X}

theorem le_sumRampPairing_sub (l : X ≤ Z) : response v a y (ind Z) - response v a y (ind X) ≤ sumRampPairing v a c y z Z - sumRampPairing v a c y z X ∧
    response v a z (ind Z) - response v a z (ind X) + c * (rk Z - rk X) ≤ sumRampPairing v a c y z Z - sumRampPairing v a c y z X := by
  have e (w) (h : ∀ N, rampFlag v N (unit a) w ≤ sumFlag v N a c y z) := le_of_limits ((tendsto_meanOn_ramp_response_ind v a w Z).sub (tendsto_meanOn_ramp_response_ind v a w X))
    ((tendsto_sumRampPairing v a c y z Z).sub (tendsto_sumRampPairing v a c y z X)) fun N _ => meanOn_sub_mono (h N) ((redAt v N).mono l)
  exact ⟨e y fun _ => le_sup_left, le_of_eq_of_le (by simp [rampPairing_shift_left]; ring) (e (z.shift c) fun _ => le_sup_right)⟩

theorem abs_sumFlag_sub {A B : (Loc v N).Sub Unit} (l : A ≤ B) (k : ℝ) :
    |(sumFlag v N a c y z).meanOn B - (sumFlag v N a c y z).meanOn A - ((base v N (unit a)).meanOn B - (base v N (unit a)).meanOn A)| ≤
      (k + |c|) * (rk B - rk A) + (spread y k + spread z k) := by
  have up : excess (sumFlag v N a c y z) (base v N (unit a)) (k + |c|) ≤ excess y 0 k + excess z 0 k := by
    refine le_trans ((integrates_excess ..).le ((integrates_excess ..).add (integrates_excess ..)) fun t => (excess_sup_le₂ ..).trans ?_)
      (add_le_add (excess_ramp_ramp_le v N (unit a) ..) (excess_ramp_ramp_le v N (unit a) ..))
    simp only [rampFlag_zero, rampFlag_shift, shift_apply]
    exact add_le_add (excess_mono₃ (Flag.step_le _ (by simp)) le_rfl) (excess_mono₃ (Flag.step_le _ (by linarith [le_abs_self c])) le_rfl)
  have down : excess (base v N (unit a)) (sumFlag v N a c y z) (k + |c|) ≤ excess 0 y k :=
    le_trans ((integrates_excess ..).le (integrates_excess ..) fun t => excess_mono₃ (by rw [rampFlag_zero]; exact Flag.step_le _ (by simp)) le_sup_left)
      (excess_ramp_ramp_le v N (unit a) ..)
  rw [abs_le, spread, spread]; constructor <;> linarith [meanOn_sub_le (sumFlag v N a c y z) (base v N (unit a)) (k + |c|) l,
    meanOn_sub_le (base v N (unit a)) (sumFlag v N a c y z) (k + |c|) l, excess_nonneg y 0 k, excess_nonneg z 0 k, excess_nonneg 0 y k, excess_nonneg 0 z k]

theorem abs_sumRampPairing_sub (l : X ≤ Z) (k : ℝ) :
    |sumRampPairing v a c y z Z - sumRampPairing v a c y z X| ≤ (k + |c|) * (rk Z - rk X) + (spread y k + spread z k) :=
  le_of_limits ((tendsto_sumRampPairing ..).sub (tendsto_sumRampPairing ..)).abs tendsto_const_nhds fun N p => by
    simpa [meanOn_base p (unit_pos a)] using abs_sumFlag_sub v N a c y z ((redAt v N).mono l) k

theorem sumRampPairing_supermodular {a δ : ℝ} (q : 0 < a) (h : ∀ N > 0, N / a * (rk (X ⊔ Z) - rk (redAt v N X ⊔ redAt v N Z)) ≤ δ) :
    sumRampPairing v a c y z X + sumRampPairing v a c y z Z ≤ sumRampPairing v a c y z (X ⊔ Z) + sumRampPairing v a c y z (X ⊓ Z) + δ := by
  have t := (((summable_spread y one_pos).add (summable_spread z one_pos)).tendsto_atTop_zero.const_mul 2).const_add
    (sumRampPairing v a c y z (X ⊔ Z) + sumRampPairing v a c y z (X ⊓ Z) + δ + 0)
  refine (ge_of_tendsto' t fun k => ?_).trans (by simp)
  refine le_of_limits ((tendsto_sumRampPairing ..).add (tendsto_sumRampPairing ..)) (((((tendsto_sumRampPairing ..).add (tendsto_sumRampPairing ..)).add_const δ).add
    (tendsto_id.const_div_atTop (2 * (k + |c|) * δ * a))).add_const _) fun N p => ?_
  have b {A B : (Loc v N).Sub Unit} (l : A ≤ B) := (lawSupportedIn_Icc_iff₄.1 (lawSupportedIn_base (v := v) p q)).imp (meanOn_sub_mono · l) (meanOn_sub_mono · l)
  have s := (b ((redAt v N).sup_le X Z)).1
  have i := (b ((redAt v N).inf_le X Z)).2
  have s' := neg_le_of_abs_le (abs_sumFlag_sub v N a c y z ((redAt v N).sup_le X Z) k)
  have i' := le_of_abs_le (abs_sumFlag_sub v N a c y z ((redAt v N).inf_le X Z) k)
  have e : rk (redAt v N X ⊓ redAt v N Z) - rk (X ⊓ Z) = rk (X ⊔ Z) - rk (redAt v N X ⊔ redAt v N Z) := by
    linarith [rk_sup_add_inf X Z, rk_sup_add_inf (redAt v N X) (redAt v N Z), (redAt v N).rk_eq X, (redAt v N).rk_eq Z]
  simp only [meanOn_const, ← mul_sub, Spec.rk_eq, e, unit_eq q, show N / (2 * a) = N / a / 2 by ring] at s i s' i'
  have r : 2 * (k + |c|) * (rk (X ⊔ Z) - rk (redAt v N X ⊔ redAt v N Z)) ≤ 2 * (k + |c|) * δ * a / N := by grw [← h N p]; field_simp; rfl
  simp only [id, one_mul]; linarith [h N p, meanOn_supermodular (sumFlag v N a c y z) (redAt v N X) (redAt v N Z)]

end GaussianFoundations.Motives.RampLaws
end
end

-- Motives/Ramps/Sheaf.lean
section
noncomputable section
namespace GaussianFoundations.Motives.RampLaws
open GaussianFoundations.Flag Sheaf MeasureTheory Set Places Filter Topology
open scoped Pointwise
variable {L : Lin} [World L] {S : Set Site} {y z w : L.SubspaceFlag} {T : Finset ℝ} {a b c c' r t N : ℝ} {X : L.Sub Unit} {V U : L.Div}

structure Fits (T : Finset ℝ) (b : ℝ) (y : L.SubspaceFlag) : Prop where
  pos : 0 < b
  bound : ∀ τ ∈ T, τ ∈ Icc (-b) b
  lawSupportedInSet : y.LawSupportedIn T
  bdl (t : ℝ) : Bdl (y t)

theorem exists_fits {A : Set L.SubspaceFlag} (f : A.Finite) (h : ∀ y ∈ A, y.Simple) : ∃ T b, ∀ y ∈ A, Fits T b y := by
  obtain ⟨T, t⟩ := ((f.eventually_all (l := atTop) (p := fun y (T : Finset ℝ) => y.LawSupportedIn T)).2 fun y m =>
    eventually_atTop.2 ((h y m).scores.imp fun _ s _ l => s.mono l)).exists
  obtain ⟨b, p, l⟩ := T.finite_toSet.isBounded.exists_pos_norm_le
  exact ⟨T, b, fun y m => ⟨p, fun τ k => abs_le.1 (l τ k), t y m, (h y m).bdl⟩⟩

theorem Fits.bounded (h : Fits T b y) : y.LawSupportedIn (Icc (-b) b) := h.lawSupportedInSet.mono h.bound

theorem Fits.add (h : Fits T b y) (k : Fits T b z) : Fits (T + T) (b + b) (y + z) := by
  refine ⟨add_pos h.pos k.pos, Finset.forall_mem_image₂.2 fun s a t c => ?_, ?_, (Simple.add ⟨⟨T, h.lawSupportedInSet⟩, h.bdl⟩ ⟨⟨T, k.lawSupportedInSet⟩, k.bdl⟩).bdl⟩
  · have := h.bound s a; have := h.bound t c; grind
  · rw [LawSupportedIn, law_add, ae_map_iff (by fun_prop) (by exact (T + T).measurableSet)]
    filter_upwards [ae_fst y z h.lawSupportedInSet, ae_snd y z k.lawSupportedInSet] with x using Finset.add_mem_add

theorem Fits.cases (h : Fits T b y) (t) : y t = ⊥ ∨ ∃ τ ∈ T, t ≤ τ ∧ y t = y τ := by
  obtain e | n := (T.filter (t ≤ ·)).eq_empty_or_nonempty
  · exact .inl (lawSupportedIn_Iio_iff.1 (h.lawSupportedInSet.mono fun x m => not_le.1 (Finset.filter_eq_empty_iff.1 e m)))
  · obtain ⟨τ, m, l⟩ := Finset.exists_min_image _ id n
    simp only [Finset.mem_filter] at m l
    exact .inr ⟨τ, m.1, m.2, h.lawSupportedInSet.step_eq fun x k => ⟨fun i => l x ⟨k, i⟩, m.2.trans⟩⟩

theorem exists_simple_off (c : S.Countable) (h : y.In (On Sᶜ ·)) : ∃ z : ℕ → L.SubspaceFlag, (∀ n, (z n).Simple ∧ (z n).In (On Sᶜ ·)) ∧ Converges z atTop y := by
  obtain ⟨A, l, a, o⟩ := h.exists_countable
  have (n : ℕ) : ∃ z : L.SubspaceFlag, (z.Simple ∧ z.In (On Sᶜ ·)) ∧ d2 z y ≤ 1 / (n + 1) := by
    obtain ⟨z, s, d, -⟩ := exists_simple y n.one_div_pos_of_nat
    obtain ⟨B, b, i⟩ := exists_sites z
    obtain ⟨g, fix, new⟩ := exists_copy a (b.mono (sdiff_subset (t := A))) c disjoint_sdiff_right
    refine ⟨_, ⟨s.perm g, fun t => On.mono (On.copy (On.mono (i t) (by simp)) fix) (union_subset l new.subset_compl_left)⟩, ?_⟩
    rwa [← o.perm_eq fix, (Map.isEmb_ofEmb _).d2]
  choose z s d using this
  exact ⟨z, s, .of_le tendsto_one_div_add_atTop_nhds_zero_nat (.of_forall d)⟩

theorem exists_simple_apart {A B : Set L.SubspaceFlag} (a : A.Countable) (b : B.Countable) (h : ∀ y ∈ A, y.In (On S ·)) (k : ∀ y ∈ B, y.In (On Sᶜ ·)) :
    ∃ (S : Set Site) (f g : L.SubspaceFlag → ℕ → L.SubspaceFlag), (∀ y ∈ A, (∀ n, (f y n).Simple ∧ (f y n).In (On S ·)) ∧ Converges (f y) atTop y) ∧
      ∀ y ∈ B, (∀ n, (g y n).Simple ∧ (g y n).In (On Sᶜ ·)) ∧ Converges (g y) atTop y := by
  choose! P l c o using fun y m => (k y m).exists_countable
  choose! f s t using fun y m => exists_simple_off (y := y) (b.biUnion c) fun t => On.mono (h y m t) (subset_compl_comm.1 (iUnion₂_subset l))
  choose! Q l' c' o' using fun y m n => (s y m n).2.exists_countable
  choose! g u using fun y m => exists_simple_off (y := y) (a.biUnion fun y m => countable_iUnion (c' y m)) fun t =>
    On.mono (o y m t) ((subset_biUnion_of_mem m).trans (subset_compl_comm.1 (iUnion₂_subset fun y m => iUnion_subset (l' y m))))
  exact ⟨_, f, g, fun y m => ⟨fun n => ⟨(s y m n).1, fun t => On.mono (o' y m n t) (subset_iUnion₂_of_subset y m (subset_iUnion _ n))⟩, t y m⟩, u⟩

variable [Sheaves L] {F G : L.Sheaf Unit}

theorem lies_rampSheaf (h : y.In (On S ·)) : Lies S (rampSheaf V T c y) := (Lies S).finsetSup fun τ _ => (Lies S).inf (lies_sheaf (h τ)) (lies_ideal _)

theorem ideal_smul_anti (h : 0 ≤ V) (l : c ≤ c') : ideal (c' • V) ≤ ideal (c • V) := ideal_anti fun i => mul_le_mul_of_nonneg_right l (h i)

theorem Fits.ideal_le (h : Fits T b y) (n : 0 ≤ V) (l : c + b ≤ c') : ideal (c' • V) ≤ rampSheaf V T c y := by
  have e := (lawSupportedIn_Icc_iff.1 h.bounded).1
  obtain k | ⟨τ, m, i, k⟩ := h.cases (-b)
  · simpa using congrArg rk (e.symm.trans k)
  · exact Finset.le_sup_of_le m (by rw [← k, e, sheaf_top, top_inf_eq]; exact ideal_smul_anti n (by linarith))

theorem inf_mul_inf_le {F' G' : L.Sheaf Unit} (f : Lies S F) (f' : Lies S F') (g : Lies Sᶜ G) (g' : Lies Sᶜ G') :
    (F ⊓ F') * (G ⊓ G') ≤ F * G ⊓ F' * G' :=
  le_inf ((Apart.mul_le_mul_left ⟨S, f, (Lies _).inf g g'⟩ inf_le_left).trans (Apart.mul_le_mul_right ⟨S, f, g⟩ inf_le_left))
    ((Apart.mul_le_mul_left ⟨S, f', (Lies _).inf g g'⟩ inf_le_right).trans (Apart.mul_le_mul_right ⟨S, f', g'⟩ inf_le_right))

theorem sup_mul_sup_le {α β : Type*} {s : Finset α} {t : Finset β} {F : α → L.Sheaf Unit} {G : β → L.Sheaf Unit} {H} (f : ∀ i, Lies S (F i))
    (g : ∀ j, Lies Sᶜ (G j)) (l : ∀ i ∈ s, ∀ j ∈ t, F i * G j ≤ H) : s.sup F * t.sup G ≤ H := by
  rw [Sheaf.mul_def, finsetSup_smul fun i _ => ⟨S, f i, (Lies _).finsetSup fun j _ => g j⟩]
  exact Finset.sup_le fun i m => by rw [smul_finsetSup fun j _ => ⟨S, f i, g j⟩]; exact Finset.sup_le (l i m)

theorem rampSheaf_mul_le (n : 0 ≤ V) (h : Fits T b y) (k : Fits T b w) (o : y.In (On S ·)) (o' : w.In (On Sᶜ ·)) (l : b ≤ c) (l' : b ≤ c') :
    rampSheaf V T c y * rampSheaf V T c' w ≤ rampSheaf V (T + T) (c + c') (y + w) := by
  refine sup_mul_sup_le (fun τ => (Lies S).inf (lies_sheaf (o τ)) (lies_ideal _)) (fun τ => (Lies _).inf (lies_sheaf (o' τ)) (lies_ideal _))
    fun σ s τ t => Finset.le_sup_of_le (Finset.add_mem_add s t) <|
      (inf_mul_inf_le (lies_sheaf (o σ)) (lies_ideal _) (lies_sheaf (o' τ)) (lies_ideal _)).trans (inf_le_inf ((Sheaf.mul_le_inf ..).trans ?_) ?_)
  · rw [← sheaf_inf (h.bdl σ) (k.bdl τ)]; exact sheaf_mono ((h.add k).bdl _) (inf_le_add y w le_rfl)
  · rw [← ideal_add (smul_div_nonneg (by linarith [(h.bound σ s).2]) n) (smul_div_nonneg (by linarith [(h.bound τ t).2]) n), ← add_smul, add_sub_add_comm]

variable [Places L] {v : L.Place}

theorem Fits.imAt_eq (h : Fits T b y) (o : HasOrder v V a) (q : 0 < a) (p : 0 < N) (l : b ≤ c) :
    imAt v N (rampSheaf V T c y) = rampFlag v N a y (c - N / (2 * a)) := by
  let Y t := T.sup fun τ => redAt v N (y τ) ⊓ base v N a (t - τ)
  have le (t) : Y t ≤ rampFlag v N a y t := Finset.sup_le fun τ _ => redAt_inf_base_le_ramp v t τ
  have ge (s t) : base v N a s ⊓ hat v N y t ≤ Y (s + t) := by
    obtain e | ⟨τ, m, i, e⟩ := h.cases t
    · simp [e]
    · exact Finset.le_sup_of_le m (by rw [inf_comm, ← e]; exact inf_le_inf_left _ (Flag.step_le _ (by linarith)))
  have tame : GaussianFoundations.Flag.Tame Y := .of_bounded (a := -(N / (2 * a)) + -b) (b := N / (2 * a) + b) (fun s t l => Finset.sup_mono_fun fun τ _ => inf_le_inf le_rfl ((base v N a).antitone (sub_le_sub_right l τ)))
    (top_le_iff.1 (le_trans (by simp [base_eq_top p q le_rfl, (lawSupportedIn_Icc_iff.1 h.bounded).1]) (ge ..)))
    (le_bot_iff.1 ((le _).trans (((ramp_between_base_shifts h.bounded).2 _).trans (by simp [base_eq_bot p q le_rfl]))))
  have cont : Continuous Y := by simp only [Y, base_apply p q]; exact .finset_sup_apply fun _ _ => continuous_const.inf ((continuous_twistAt p).comp (by fun_prop))
  refine Eq.trans ?_ ((le _).antisymm ((add_le_iff (w := ofSteps Y tame fun _ => tendsto_rk cont.continuousWithinAt)).2 ge _))
  rw [rampSheaf, imAt_finsetSup]
  refine Finset.sup_congr rfl fun τ m => ?_
  have := (o.regular q).imAt_inf_ideal p (o.smul (c := c - τ) (by linarith [(h.bound τ m).2])) (sheaf (y τ))
  simp only [Lin.Sub.pow_unit] at this
  rw [this, imAt_sheaf _ _ (h.bdl τ), base_apply p q]; congr 2; field_simp; ring

theorem sat_of_ideal_le (l : ideal U ≤ F) : sat F = ⊤ := top_le_iff.1 (by simpa using sat.mono l)

theorem tail_deep (o : HasOrder v U r) (l : ideal U ≤ F) (x : Bdl X) (k : r ≤ t) : tail (sheaf X ⊓ F) v t = 1 - rk X := by
  refine le_antisymm ((tail_anti (inf_le_inf_left _ l) v t).trans ?_) (le_trans (by simp [sheafCorank, x, sat_of_ideal_le l]) (corank_le_tail ..))
  simp [tail_inf (I := sheaf X) (I' := ideal U) ⟨univ, by simp⟩, o.tail_ideal (o.nonneg.trans k), k.not_gt, tail_sheaf, sheafCorank, x]

theorem lenTo_deep (o : HasOrder v U r) (q : 0 < r) (l : ideal U ≤ F) (x : Bdl X) (k : r ≤ N) :
    lenTo (sheaf X ⊓ F) v N = N * rk (imAt v N F ⊓ redAt v N X) := by
  rw [← (o.regular q).rk_imAt (q.trans_le k), (o.regular q).imAt_inf (q.trans_le k) o k _ (by simpa), imAt_sheaf _ _ x, inf_comm]

theorem locLen_deep (o : HasOrder v U r) (l : ideal U ≤ F) (x : Bdl X) : locLen (sheaf X ⊓ F) v = r * rk X - lenTo (sheaf X ⊓ F) v r := by
  have e : sheafCorank (sheaf X ⊓ F) = 1 - rk X := by simp [sheafCorank, x, sat_of_ideal_le l]
  rw [locLen, setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := Ioc 0 r) measurableSet_Ioi Ioc_subset_Ioi_self
    fun t m => by rw [tail_deep o l x (by grind), e, sub_self]]
  have := integral_sub (integrable_const (rk X)) (integrableOn_sub_tail (sheaf X ⊓ F) 1 v 0 r)
  simp only [e, lenTo]; convert this using 1
  · congr with t; ring
  · simp [o.nonneg]

theorem lenTo_mul (o : HasOrder v U r) (l : ideal U ≤ F) (l' : ideal U ≤ G) (x : Bdl X) (i : On S X) (f : Lies S F) (g : Lies Sᶜ G) (k : r + r ≤ N) :
    lenTo (sheaf X ⊓ F * G) v N = lenTo (sheaf X ⊓ F) v N - rk X * (N - lenTo G v N) := by
  have r0 := o.nonneg
  have rN : r ≤ N := by linarith
  have p := r0.trans rN
  have e : sheaf X ⊓ F * G = (sheaf X ⊓ F) * G := by
    rw [mul_comm, mul_comm _ G, inf_comm, inf_comm _ F]; exact (smul_inf_sheaf (Apart.symm ⟨S, f, g⟩) (Apart.symm ⟨S, lies_sheaf i, g⟩)).symm
  have big {t} (h : r ≤ t) : law (sheaf X ⊓ F) v (Ioi (.ofReal t)) = .ofReal (1 - rk X) := by rw [← tail_deep o l x h, tail, ofReal_measureReal]
  have a : ∀ᵐ t ∂law G v, t ≤ .ofReal r := by
    have := tail_deep o l' Bdl.top le_rfl
    simpa [ae_iff, tail, measureReal_eq_zero_iff, Ioi_def] using this
  have b := ae_eq_of_subset_of_measure_ge (Ioi_subset_Ioi (ENNReal.ofReal_le_ofReal rN)) ((big le_rfl).trans (big rN).symm).le
    measurableSet_Ioi.nullMeasurableSet (measure_ne_top _ _)
  have c : ∀ᵐ s ∂law (sheaf X ⊓ F) v, ∫⁻ t, min (s + t) (.ofReal N) ∂law G v =
      min s (.ofReal N) + (Ioi (.ofReal r))ᶜ.indicator (fun _ => ∫⁻ t, min t (.ofReal N) ∂law G v) s := b.mono fun s e => by
    by_cases h : s ∈ Ioi (.ofReal r)
    · have : .ofReal N ≤ s := le_of_lt (e.mpr h)
      rw [indicator_of_notMem (not_not.2 h)]; simp [this, le_add_right this]
    · have h' : s ≤ .ofReal r := not_lt.1 h
      rw [indicator_of_mem (mem_compl h), min_eq_left (h'.trans (ENNReal.ofReal_le_ofReal rN))]
      refine (lintegral_congr_ae (g := fun t => s + min t (.ofReal N)) (a.mono fun t j => ?_)).trans (by simp [lintegral_add_left])
      dsimp only
      rw [min_eq_left (j.trans (ENNReal.ofReal_le_ofReal rN)), min_eq_left ((add_le_add h' j).trans (by rw [← ENNReal.ofReal_add r0 r0]; gcongr))]
  have n (H : L.Sheaf Unit) : 0 ≤ N - lenTo H v N := sub_nonneg.2 ((lenTo_mono le_top v le_rfl).trans (by simp [lenTo_top v p]))
  have := lintegral_min_law ((sheaf X ⊓ F) * G) v p
  rw [law_mul ⟨S, (Lies S).inf (lies_sheaf i) f, g⟩, Measure.lintegral_conv (by fun_prop), lintegral_congr_ae c, lintegral_add_left (by fun_prop),
    lintegral_indicator_const measurableSet_Ioi.compl, ← ofReal_measureReal, measureReal_compl measurableSet_Ioi, ← tail, tail_deep o l x le_rfl] at this
  simp only [lintegral_min_law _ v p, Nat.card_unique, Nat.cast_one, one_mul, probReal_univ, sub_sub_cancel] at this
  replace := congrArg ENNReal.toReal this
  rw [ENNReal.toReal_add (by simp) (by finiteness)] at this
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (n _), ENNReal.toReal_ofReal (rk_nonneg X)] at this
  rw [e]; linarith

theorem Fits.lenTo_eq (h : Fits T b y) (o : HasOrder v V a) (x : Bdl X) :
    lenTo (sheaf X ⊓ rampSheaf V T b y) v ((b + b) * a) = a * (b * rk X + response v a y (ind X)) := by
  obtain rfl | q := o.nonneg.eq_or_lt
  · simp
  have p := h.pos
  rw [lenTo_deep (o.smul (add_pos p p).le) (by positivity) (h.ideal_le o.effective le_rfl) x le_rfl, show (b + b) * a = 2 * a * b by ring,
    h.imAt_eq o q (by positivity) le_rfl, response_ind_eq_lenIn_ramp v q p h.bounded, lenIn, mul_div_cancel_left₀ _ (by positivity), sub_self]; ring

end GaussianFoundations.Motives.RampLaws
end
end

-- Motives/Readings/Values/Entropy.lean
section
noncomputable section
namespace GaussianFoundations.Motives.Readings.Values
open Set Function GaussianFoundations.Flag Filter Topology
variable {L : Lin} [World L] {ℓ w a b : ℕ} {I Ω α β : Type} [two : Fact (1 < ℓ)] (R : SitedCharts L ℓ I)

def ofCharts : Lists L I (Fin ℓ) := ⟨R.gate, fun T => R.q (ones T), R.gate_smul_q_ones, fun ε p => ⟨0, fun S T l => by
  have := R.d2_flag_of_factors (.digits S) (.digits T) fun _ _ h => restrict_eq_iff_eqOn.2 ((restrict_eq_iff_eqOn.1 h).mono l)
  simp [← this]; positivity⟩⟩

theorem flag_ofCharts {k : _ → α} (h : Reads k a) : (ofCharts R).flag k = R.flag k :=
  let ⟨_, _, _, _, _, e⟩ := h.exists_chart h.finitary.choose_spec; ((ofCharts R).flag_eq e).trans (R.flag_eq e).symm

theorem exists_copies [Infinite I] [Finite Ω] [Finite α] [Finite β] {π : (I → Fin ℓ) → Ω} (s : Samples π) {f : Ω → α} {g : Ω → β} (u : Uniform f) (v : Uniform g)
    (c : Nat.card Ω = ℓ ^ w) (ca : Nat.card α = ℓ ^ a) (cb : Nat.card β = ℓ ^ b) (m : ℕ) : ∃ ρ : _ → Fin m → Ω, Samples ρ ∧
    d2 (R.flag fun x i => f (ρ x i)) (R.flag fun x i => g (ρ x i)) ^ 2 = m * d2 (R.flag fun x => f (π x)) (R.flag fun x => g (π x)) ^ 2 := by
  rw [← Fintype.card_fin ℓ] at c ca cb
  induction m with
  | zero => exact ⟨fun _ => Fin.elim0, s.comp (f := fun _ => Fin.elim0) (have : Nonempty Ω := ⟨π 0⟩; .of_fibre (by simp [eq_iff_true_of_subsingleton])),
      by simpa using R.flag_congr (by simp)⟩
  | succ m ih =>
    obtain ⟨ρ, t, ih⟩ := ih
    obtain ⟨T, d⟩ := t.finitary
    obtain ⟨π', s', d'⟩ := exists_samples c T
    have pow {α : Type} {a} (c : Nat.card α = Fintype.card (Fin ℓ) ^ a) : Nat.card (Fin m → α) = Fintype.card (Fin ℓ) ^ (a * m) := by simp [Nat.card_fun, c, pow_mul]
    have split {α : Type} [Finite α] {a} {f : Ω → α} (u : Uniform f) (c : Nat.card α = Fintype.card (Fin ℓ) ^ a) :
        let y := R.flag fun x i => f (ρ x i); let z := R.flag fun x => f (π' x)
        (R.flag fun x i => f (Fin.cons (α := fun _ => Ω) (π' x) (ρ x) i)) = y + z ∧ y.In (On (R.site '' T) ·) ∧ z.In (On (R.site '' (↑T)ᶜ) ·) ∧ y.mean = 0 := by
      have h := (t.comp u.pi).reads (pow c); have k := (s'.comp u).reads c
      have e := dependsOn_map d fun x i => f (x i); have e' := dependsOn_map d' f
      exact ⟨(R.flag_congr (by simp [funext_iff, Fin.forall_fin_succ, and_comm])).trans (R.flag_indep h k (h.pair k e e')).1,
        R.on_of (R.of_flag h e), R.on_of (R.of_flag k e'), R.mean_flag h⟩
    refine ⟨fun x => Fin.cons (π' x) (ρ x), (Samples.of_reads ((t.reads (pow c)).pair (s'.reads c) d d') (by rw [Nat.card_prod, pow c, c, pow_add])).comp
      (.equiv ((Equiv.prodComm ..).trans (Fin.consEquiv fun _ => Ω))), ?_⟩
    obtain ⟨e, y, z, o⟩ := split u ca; obtain ⟨e', y', z', o'⟩ := split v cb
    obtain ⟨γ, q⟩ := s.exists_gate_comp_eq_of_samples s'
    rw [e, e', (Flag.factors_on (Set.disjoint_image_of_injective R.site.injective disjoint_compl_right)).d2_add_sq y z y' z', ih, o, o']; simp only [← q]
    rw [R.flag_comp_eq_gate_inv_smul ((s.comp u).reads ca), R.flag_comp_eq_gate_inv_smul ((s.comp v).reads cb), d2_aut]; push_cast; ring

theorem condEntropy_eq [Fintype Ω] [Nonempty Ω] {π : (I → Fin ℓ) → Ω} (s : Samples π) {k : _ → α} {k' : _ → β} (h : Reads k' b) {γ : Type} {f : Ω → γ}
    (e : ∀ x y, k x = k y ∧ k' x = k' y ↔ f (π x) = f (π y)) : condEntropy k k' = entropy ℓ f - b := by
  rw [entropy, ← Fintype.expect_const (ι := Ω) (b : ℝ), ← Finset.expect_sub_distrib, ← s.integral, condEntropy]; congr with x
  simp only [e]; rw [h.fibre, s.pr (f · = f (π x)), Real.logb_div (by positivity) (prob_pos₅ (p := (f · = f (π x))) rfl).ne']
  simp [Real.logb_pow, Real.logb_self_eq_one (Nat.one_lt_cast.2 two.out)]; ring

instance hasEntropy : HasEntropy := ⟨fun {L _ ℓ two I _} R _ _ k k' n n' h h' => by
  classical
  obtain ⟨T, d⟩ := h.finitary.pair h'.finitary
  obtain ⟨f, u, e⟩ := exists_register h (dependsOn_map d (·.1))
  obtain ⟨g, v, e'⟩ := exists_register h' (dependsOn_map d (·.2))
  have s := Samples.digits (A := Fin ℓ) T
  have c : Nat.card (T → Fin ℓ) = ℓ ^ T.card := by simp
  rw [R.flag_congr e, R.flag_congr e', condEntropy_eq s h' (f := fun x => (f x, g x)) (by simp [e, e']),
    condEntropy_eq s h (f := fun x => (f x, g x)) (by simp [e, e', and_comm])]
  have ex := (ofCharts R).exists_registers
  rw [Fintype.card_fin] at ex; obtain ⟨V, eq⟩ := ex
  set H := entropy ℓ fun x => (f x, g x)
  have t : Continuous fun ε => √(H + ε - n') + √(H + ε - n) + 2 * (ε * √(H + ε) + ε) := by fun_prop
  refine ge_of_tendsto ((t.tendsto' 0 _ (by simp)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))) (eventually_nhdsWithin_of_forall fun ε (p : 0 < ε) => ?_)
  obtain ⟨δ, q, C, key⟩ := V.usually p
  obtain ⟨m, ⟨b, r, ψ, le : _ ≤ (H + ε) * _, w, rare⟩, big, m0⟩ := ((above two.out c (fun x => (f x, g x)) p q).and <|
    (((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop p).eventually_ge_atTop C).and (eventually_gt_atTop 0)).exists
  have size n : Nat.card (Fin m → Fin n → Fin ℓ) = ℓ ^ (n * m) := by simp [pow_mul]
  have half {n} (φ : _ → Fin n → Fin ℓ) (u : Uniform fun x => φ (f x, g x)) :
      d2 (V.flag fun (x : Fin m → _) i => φ (f (x i), g (x i))) (V.flag r) ≤ (√(H + ε - n) + ε * √(H + ε) + ε) * √m := by
    refine (key (b := b) (size n) (by simp) u.pi w rare fun x y a b e => funext fun i =>
      congrArg φ (congrFun ((not_not.1 a).trans (e ▸ (not_not.1 b).symm)) i)).trans ?_
    grw [le, big, Nat.cast_mul, ← sub_mul]; simp; linarith
  obtain ⟨ρ, t, sq⟩ := exists_copies R (a := n) (b := n') s u v c (by simp) (by simp) m
  rw [← flag_ofCharts R ((t.comp u.pi).reads (n := n * m) (by simp [pow_mul])), ← flag_ofCharts R ((t.comp v.pi).reads (n := n' * m) (by simp [pow_mul])),
    eq (fun x i => f (x i)) (fun x i => g (x i)) t] at sq
  have := (d2_triangle ..).trans (add_le_add (half Prod.fst u) ((d2_comm ..).trans_le (half Prod.snd v)))
  rw [← Real.sqrt_sq (d2_nonneg ..), sq, Real.sqrt_mul m.cast_nonneg, Real.sqrt_sq (d2_nonneg ..)] at this
  exact le_of_mul_le_mul_left (this.trans_eq (by ring)) (by positivity)⟩

end GaussianFoundations.Motives.Readings.Values
end
end

