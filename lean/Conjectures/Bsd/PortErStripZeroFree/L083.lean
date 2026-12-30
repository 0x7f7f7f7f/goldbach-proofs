import Conjectures.Bsd.PortErStripZeroFree.L072
import Conjectures.Bsd.PortErStripZeroFree.L073
import Conjectures.Bsd.PortErStripZeroFree.L075

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- CurveSquare/Composition/Intersections.lean
section
noncomputable section
namespace GaussianFoundations.Rules.Compose
open Filter
variable {L : Lin}

scoped instance fgx953_1 : FoundationFieldType (@Finset.hasSups) := @Finset.hasSups
scoped instance : DecidableEq (L.Sub Unit) := Classical.decEq _

abbrev Family (L : Lin) := Finset (L.Sub Unit × L.Sub Unit)

variable {G H : Family L} {A B : L.Sub Unit} {f f' : L.Sub Unit → L.Sub Unit}

def meet (f g : L.Sub Unit → L.Sub Unit) (G : Family L) : L.Sub Unit := G.inf fun p => f p.1 ⊔ g p.2

def two (A B : L.Sub Unit) : Family L := {(A, ⊥)} ∪ {(⊥, B)}

@[simp] theorem meet_empty : meet f f' ∅ = ⊤ := rfl
@[simp] theorem meet_singleton : meet f f' {(A, B)} = f A ⊔ f' B := Finset.inf_singleton
@[simp] theorem meet_union : meet f f' (G ∪ H) = meet f f' G ⊓ meet f f' H := Finset.inf_union

theorem meet_sups : meet f f' (G ⊻ H) = G.inf fun p => H.inf fun q => f (p.1 ⊔ q.1) ⊔ f' (p.2 ⊔ q.2) := Finset.inf_image₂_left ..

variable [World L] {Z : Flow} {C : Square L Z} {S S' : Set Site} {x y : Factor C}

theorem finsetInf_sup {α : Type*} {s : Finset α} {X : α → L.Sub Unit} (i : ∀ a ∈ s, Indep (X a) A) : s.inf X ⊔ A = s.inf fun a => X a ⊔ A := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ h =>
    rw [Finset.forall_mem_cons] at i
    rw [Finset.inf_cons, Finset.inf_cons, ← h i.2, inf_sup i.1 ((Apart A).finsetInf i.2)]

theorem Core.val (h : Core C S B) : ∀ᶠ z in C.generic, C.dom z B ∧ Core C S (C.val z B) := by
  filter_upwards [C.eventually_dom h.1, C.on_val h.1 h.2.2] with z d o using ⟨d, Core.of_const (C.const_val d) o⟩

theorem Core.Γ (h : Core C S A) (x : Factor C) : Core C (S ∪ x.sites) (x.Γ A) :=
  Core.of_const (x.const_Γ A) (x.on_Γ Set.subset_union_right (On.inl h.2.2))

theorem Γ_sup_Γ (a : Core C S A) (b : Core C S B) (i : Indep A B) (dx : Disjoint S x.sites) (dy : Disjoint S y.sites) (d : Disjoint x.sites y.sites) :
    y.Γ (x.Γ A ⊔ B) = x.Γ A ⊔ y.Γ B :=
  y.Γ_sup_const (indep_Γ x i.symm (Core.off b dx).2).symm (Core.off b dy) (x.const_Γ A) (Core.off (Core.Γ a x) (dy.union_left d)).2

variable (C) in
def Good (S : Set Site) (G : Family L) : Prop := ∀ p ∈ G, Core C S p.1 ∧ Core C S p.2 ∧ Indep p.1 p.2

def frozen (z : C.Point) (G : Family L) : L.Sub Unit := meet id (fun B => C.val z B) G

@[simp] theorem frozen_singleton (z : C.Point) : frozen z {(A, B)} = A ⊔ C.val z B := meet_singleton
@[simp] theorem frozen_union (z : C.Point) : frozen z (G ∪ H) = frozen z G ⊓ frozen z H := meet_union
@[simp] theorem frozen_two (z : C.Point) : frozen z (two A B) = A ⊓ C.val z B := by rw [two, frozen_union]; simp

namespace Good

theorem left (h : Core C S A) : Good C S {(A, ⊥)} := by simpa [Good]
theorem right (h : Core C S B) : Good C S {(⊥, B)} := by simpa [Good]
theorem union (g : Good C S G) (h : Good C S H) : Good C S (G ∪ H) := Finset.forall_mem_union.2 ⟨g, h⟩
theorem two (a : Core C S A) (b : Core C S B) : Good C S (two A B) := (left a).union (right b)

theorem sups (g : Good C S G) (h : Good C S' H) (d : Disjoint S S') : Good C (S ∪ S') (G ⊻ H) :=
  Finset.forall_sups_iff.2 fun p m q n =>
    have ⟨a, b, i⟩ := g p m; have ⟨a', b', j⟩ := h q n
    ⟨Class.sup _ (Core.inl a _) (Core.inr a' _), Class.sup _ (Core.inl b _) (Core.inr b' _),
      (i.sup_right (Core.indep a b' d)).sup_left ((Core.indep a' b d.symm).sup_right j)⟩

variable (g : Good C S G)
include g

theorem core_left (x : Factor C) : Core C (S ∪ x.sites) (meet x.Γ id G) :=
  Class.finsetInf _ fun p m => Class.sup _ (Core.Γ (g p m).1 x) (Core.inl (g p m).2.1 _)

theorem core_right (y : Factor C) : Core C (S ∪ y.sites) (meet id y.Γ G) :=
  Class.finsetInf _ fun p m => Class.sup _ (Core.inl (g p m).1 _) (Core.Γ (g p m).2.1 y)

theorem Γ_left (dx : Disjoint S x.sites) (dy : Disjoint S y.sites) (d : Disjoint x.sites y.sites) : y.Γ (meet x.Γ id G) = meet x.Γ y.Γ G :=
  (y.Γ_finsetInf ..).trans <| Finset.inf_congr rfl fun p m => Γ_sup_Γ (g p m).1 (g p m).2.1 (g p m).2.2 dx dy d

theorem Γ_right (dx : Disjoint S x.sites) (dy : Disjoint S y.sites) (d : Disjoint x.sites y.sites) : x.Γ (meet id y.Γ G) = meet x.Γ y.Γ G :=
  (x.Γ_finsetInf ..).trans <| Finset.inf_congr rfl fun p m => by
    simpa only [sup_comm, id] using Γ_sup_Γ (g p m).2.1 (g p m).1 (g p m).2.2.symm dy dx d.symm

theorem eventually : ∀ᶠ z in C.generic, ∀ p ∈ G, C.dom z p.2 ∧ Core C S (p.1 ⊔ C.val z p.2) :=
  G.eventually_all.2 fun p m => (Core.val (g p m).2.1).mono fun _ h => ⟨h.1, Class.sup _ (g p m).1 h.2⟩

theorem core_frozen : ∀ᶠ z in C.generic, Core C S (frozen z G) := g.eventually.mono fun _ h => Class.finsetInf _ fun p m => (h p m).2

theorem val_left (d : Disjoint S x.sites) : ∀ᶠ z in C.generic, C.dom z (meet x.Γ id G) ∧ C.val z (meet x.Γ id G) = x.Γ (frozen z G) := by
  suffices k : ∀ p ∈ G, ∀ᶠ z in C.generic, C.dom z (x.Γ p.1 ⊔ p.2) ∧ C.val z (x.Γ p.1 ⊔ p.2) = x.Γ (p.1 ⊔ C.val z p.2) from
    (G.eventually_all.2 k).mono fun z h => ⟨Class.finsetInf _ fun p m => (h p m).1, ((C.val z).map_finsetInf fun p m => (h p m).1).trans <|
      (Finset.inf_congr rfl fun p m => (h p m).2).trans (x.Γ_finsetInf ..).symm⟩
  intro p m
  obtain ⟨a, b, T, t, t'⟩ := g p m
  filter_upwards [Core.val b, C.on_val b.1 t', Core.val (Core.Γ a x), C.val_const (x.const_Γ p.1)] with z h o k e
  refine ⟨Class.sup _ k.1 h.1, ?_⟩
  rw [(C.val z).map_sup k.1 h.1, e, sup_comm p.1, x.Γ_sup_const (On.indep_compl t o).symm (Core.off a d) (C.const_val h.1) (Core.off h.2 d).2, sup_comm]

theorem frozen_sups (h : Good C S' H) (d : Disjoint S S') : ∀ᶠ z in C.generic, frozen z (G ⊻ H) = frozen z G ⊔ frozen z H := by
  filter_upwards [g.eventually, h.eventually, h.core_frozen] with z g h k
  refine meet_sups.trans (.trans (Finset.inf_congr rfl fun p m => ?_) (finsetInf_sup fun p m => Core.indep (g p m).2 k d).symm)
  rw [sup_comm]
  refine .trans (Finset.inf_congr rfl fun q n => ?_) (finsetInf_sup fun q n => Core.indep (h q n).2 (g p m).2 d.symm).symm
  simp only [id, (C.val z).map_sup (g p m).1 (h q n).1]; ac_rfl

theorem le_iff {R} (b : Core C S B) (r : IsProfile R) (d : Disjoint S x.sites) :
    ∀ᶠ z in C.generic, meet x.Γ id G ≤ B ⊔ x.K R ↔ x.Γ (frozen z G) ≤ C.val z B ⊔ x.van (C.graph z R) := by
  filter_upwards [g.val_left d, Core.val b, x.val_K] with z h b k
  rw [← (C.val z).le_iff h.1 (Class.sup _ b.1 (k R r).1), h.2, (C.val z).map_sup b.1 (k R r).1, (k R r).2]

theorem len_iff [C.Wide] {R} (s : S.Countable) (b : Core C S B) (r : IsProfile R) :
    (∀ x : Factor C, Disjoint S x.sites → meet x.Γ id G ≤ B ⊔ x.K R) ↔ ∀ᶠ z in C.generic, C.len (C.graph z R) (frozen z G) (C.val z B) ≤ 0 := by
  refine ⟨fun h => ?_, fun h x d => ?_⟩
  · obtain ⟨x, t, d⟩ := exists_wider C s
    filter_upwards [g.core_frozen, Core.val b, eventually_countable_forall.2 fun n => g.le_iff b r (d n)] with z c b k
    exact len_nonpos t d c (C.const_val b.1) (Core.on b.2) tendsto_const_nhds fun n => by simp [excess_eq_zero₂.2 ((k n).1 (h _ (d n)))]
  · obtain ⟨z, h, c, k, b⟩ := (h.and <| g.core_frozen.and <| (g.le_iff b r d).and (Core.val b)).exists
    exact k.2 (by simpa using le_of_len x d c (C.const_val b.1) (Core.on b.2) h 0)

end Good
end GaussianFoundations.Rules.Compose
end
end

-- CurveSquare/Composition/UpperBoundTerm.lean
section
noncomputable section
namespace GaussianFoundations.Rules.Compose
open Filter Topology MeasureTheory
variable {L : Lin} [World L] {Z : Flow} {C : Square L Z} {S S' : Set Site} {x y : Factor C} {G : Family L} {A B B' K₀ K K' : L.Sub Unit}
  {R R' : Z → ℝ} {u v w : ℝ}

variable (C) in
structure Cell (S : Set Site) (G : Family L) (B B' : L.Sub Unit) (R : Z → ℝ) : Prop where
  countable : S.Countable
  good : Good C S G
  core : Core C S B
  core' : Core C S B'
  le : B ≤ B'
  fin : C.Fin R
  lies (x : Factor C) : Disjoint S x.sites → meet x.Γ id G ≤ B'
  vanishes (x : Factor C) : Disjoint S x.sites → meet x.Γ id G ≤ B ⊔ x.K R

theorem Cell.isSubbundlePair_of_cell (c : Cell C S G B B' R) : IsSubbundlePair B B' := ⟨Core.bundle_of_core c.core, Core.bundle_of_core c.core', c.le⟩

theorem integral_le_h0 (q : IsSubbundlePair B B') {f : ℝ → ℝ} (c d w : ℝ) (p : 0 ≤ f) (h : ∀ t, f t ≤ c + d * max (t + w) 0) :
    ∫ t, f t ∂slopes B B' ≤ (rk B' - rk B) * c + d * h0 B B' w := by
  have i : Integrable (fun t => d * max (t + w) 0) (slopes B B') := (((integrable_slopes q).add (integrable_const w)).pos_part).const_mul d
  refine (integral_mono_of_nonneg (.of_forall p) ((integrable_const c).add i) (.of_forall h)).trans_eq ?_
  rw [integral_add' (integrable_const c) i, integral_const, integral_const_mul, slopes_univ q, h0_eq_integral q, smul_eq_mul]

variable [C.Wide]

namespace Cell

theorem empty : Cell C ∅ ∅ ⊥ ⊤ 0 := ⟨by simp, by simp [Good], by simp, by simp, le_top, .zero, by simp, by simp⟩

theorem cons [C.Subadditive] (c : Cell C S G B B' R) (k : Cell C S' (two A K') K K' R') (d : Disjoint S S') (a : Core C S' A) (k₀ : Core C S' K₀) (l : K₀ ≤ K) :
    Cell C (S ∪ S') (G ⊻ two A K₀ ∪ {(⊥, B)} ⊻ two A K') (B ⊔ K) (B' ⊓ K' ⊔ (B ⊔ K)) (R + R') := by
  have g := (c.good.sups (.two a k₀) d).union ((Good.right c.core).sups k.good d)
  have b := Class.sup _ (Core.inl c.core S') (Core.inr k.core S)
  have s := c.countable.union k.countable; have f := (Square.Subadditive.out c.fin k.fin).1
  refine ⟨s, g, b, Class.sup _ (Class.inf _ (Core.inl c.core' _) (Core.inr k.core' _)) b, le_sup_right, f, fun x e => ?_, (g.len_iff s b f.profile).2 ?_⟩
  · rw [Set.disjoint_union_left] at e
    rw [← corner_eq c.le k.le, meet_union]
    refine inf_le_inf (le_trans ?_ (sup_le_sup (c.lies x e.1) l)) (by simp [meet, two])
    erw [meet_sups, meet, finsetInf_sup fun p m =>
      Core.indep (Class.sup _ (Core.Γ (c.good p m).1 x) (Core.inl (c.good p m).2.1 _)) k₀ (d.union_left e.2.symm)]
    exact Finset.inf_mono_fun fun p _ => by simp [two, sup_assoc]
  · filter_upwards [(c.good.len_iff c.countable c.core c.fin.profile).1 c.vanishes, (k.good.len_iff k.countable k.core k.fin.profile).1 k.vanishes,
      c.good.core_frozen, k.good.core_frozen, (Good.two a k₀).core_frozen, Core.val c.core, Core.val k.core, Core.val k.core', Core.val k₀,
      c.good.frozen_sups (.two a k₀) d, (Good.right c.core).frozen_sups k.good d] with z h h' g₁ g₂ g₃ v₁ v₂ v₃ v₄ e₁ e₂
    rw [frozen_union, e₁, e₂, frozen_singleton, bot_sup_eq, (C.val z).map_sup v₁.1 v₂.1, C.graph_add z c.fin.profile k.fin.profile]
    refine len_corner c.countable k.countable d g₁ g₂ g₃ (C.const_val v₁.1) (Core.on v₁.2) (C.const_val v₂.1) (Core.on v₂.2) ?_ ?_ h h' <;>
      simp only [frozen_two]
    exacts [inf_le_inf_left _ ((C.val z).mono v₄.1 v₃.1 (l.trans k.le)), inf_le_of_right_le ((C.val z).mono v₄.1 v₂.1 l)]

variable (c : Cell C S G B B' R)
include c

theorem h0_le (dy : Disjoint S y.sites) (p : 0 ≤ u) :
    y.width * h0 (meet id y.Γ G ⊓ y.Γ B) (meet id y.Γ G) u ≤ ∫ t, C.V R u (t + y.width) ∂slopes B B' := by
  obtain ⟨x, t, d⟩ := exists_wider C (c.countable.union y.countable)
  have m := c.good.core_right y; have n := Core.Γ c.core y
  have z := (((tendsto_h1 (isSubbundlePair_bot (Core.bundle_of_core (Class.inf _ m n)))).comp t).const_mul y.width).const_add (∫ t, C.V R u (t + y.width) ∂slopes B B')
  rw [mul_zero, add_zero] at z
  refine ge_of_tendsto z ((t.eventually_ge_atTop u).mono fun i l => ?_)
  specialize d i; dsimp; generalize x i = x at d l
  have ⟨dx, dxy⟩ := Set.disjoint_union_left.1 d
  have b := Core.off c.core dx; have b' := Core.off c.core' dx; have := Core.off c.core dy; have := Core.off c.core' dy; have := x.bundle_kernel_of_finite c.fin
  have a := (adds_layer (isSubbundlePair_bot (Y := x.K R ⊓ x.T u) (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_)))) c.isSubbundlePair_of_cell
    (On.indep_compl (S := x.sites) (Class.prod _ (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_)))) (Class.prod _ b.2 b'.2))).symm
  simp only [Lin.Sub.pow_unit, bot_inf_eq, sup_bot_eq] at a
  have k : (x.Γ (meet id y.Γ G) ⊔ y.Γ B) ⊓ (x.T u ⊔ y.Γ B) ≤ y.Γ (B ⊔ x.K R ⊓ x.T u ⊓ B') := by
    rw [← sup_inf_assoc_of_le _ c.le, sup_comm B, inf_sup x.indep x.indep, inf_right_comm, y.Γ_inf,
      y.Γ_sup_const (X := x.T u) x.indep, c.good.Γ_right dx dy dxy.symm, ← c.good.Γ_left dx dy dxy.symm]
    exact inf_le_inf_right _ (sup_le (y.Γ_mono (le_inf (sup_comm B _ ▸ c.vanishes x dx) (c.lies x dx))) (y.Γ_mono (le_inf le_sup_right c.le)))
  have h₁ := mul_le_mul_of_nonneg_left (excess_mono₃ k (le_refl (y.Γ B))) y.width_pos.le
  rw [excess_of_ge₂ (y.Γ_mono le_sup_left), mul_sub, y.rk_Γ (B ⊔ _), y.rk_Γ B] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (h₁.trans (sub_le_iff_le_add'.2 (h0_subadd (isSubbundlePair_bot c.isSubbundlePair_of_cell.1) a.isSubbundlePair_tensor y.width))) x.width_pos.le
  simp only [a.h0_eq, ← integral_const_mul, x.h0_K_T c.fin.1 l] at h₂
  linarith [mul_le_mul_of_nonneg_left (h0_quot_le x (Core.off m d) (Core.bundle_of_core m) (y.const_Γ B) (Core.off n d).2 p l) y.width_pos.le]

theorem excess_term_upper_bound (k : Core C S' A) (s : Disjoint S S') (dx : Disjoint (S ∪ S') x.sites) (dy : Disjoint (S ∪ S') y.sites) (d : Disjoint x.sites y.sites)
    {a a' : ℝ} (p : 0 ≤ x.width + a) (p' : 0 ≤ y.width + a') :
    x.width * y.width * exc (meet x.Γ y.Γ (G ⊻ {(A, ⊥)})) (meet x.Γ y.Γ ({(⊥, B)} ⊻ {(A, ⊥)})) ≤
      (1 - rk A) * ((rk B' - rk B) * C.V R (x.width + a) (y.width + a') + (x.width + a) * h0 B B' (-a')) +
        ((rk B' - rk B) * (y.width + a') + h0 B B' (-a')) * h0 A ⊤ (-a) := by
  have ⟨dx₁, dx₂⟩ := Set.disjoint_union_left.1 dx; have ⟨dy₁, dy₂⟩ := Set.disjoint_union_left.1 dy
  have s' := s.union_left dy₂.symm; have o := c.fin.1
  have e {G} (g : Good C S G) : meet x.Γ y.Γ (G ⊻ {(A, ⊥)}) = x.Γ (meet id y.Γ G ⊔ A) := by
    erw [← (g.sups (.left k) s).Γ_right dx dy d, meet_sups, meet,
      finsetInf_sup fun p m => Core.indep (Class.sup _ (Core.inl (g p m).1 _) (Core.Γ (g p m).2.1 y)) k s']
    simp [sup_right_comm]
  have m := c.good.core_right y; have n := Class.inf _ m (Core.Γ c.core y); have h u := c.h0_le (u := u) dy₁
  rw [e c.good, e (.right c.core), meet_singleton, id, bot_sup_eq]
  generalize meet id y.Γ G = M at *
  have q : IsSubbundlePair (M ⊓ y.Γ B) M := ⟨Core.bundle_of_core n, Core.bundle_of_core m, inf_le_left⟩
  have t := (adds_sup_pow q (Core.bundle_of_core k) (On.indep (Class.prod _ (Core.on n) (Core.on m)) (Core.on k) s')).symm
  simp only [Lin.Sub.pow_unit] at t
  have := Core.off m (dx₁.union_left d.symm); have := Core.off k dx₂; have := Core.off c.core dx₁
  have h₁ := mul_le_mul_of_nonneg_left (excess_mono₃ (le_refl (x.Γ (M ⊔ A))) (x.Γ_mono (sup_le_sup_right (inf_le_right : M ⊓ y.Γ B ≤ _) A))) x.width_pos.le
  rw [excess_of_ge₂ (x.Γ_mono t.isSubbundlePair_tensor.le), mul_sub, x.rk_Γ (M ⊔ A), x.rk_Γ (_ ⊔ A)] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (h₁.trans (sub_le_iff_le_add'.2 (h0_subadd (isSubbundlePair_bot t.isSubbundlePair_tensor.1) t.isSubbundlePair_tensor x.width))) y.width_pos.le
  rw [t.h0_eq, ← integral_const_mul, mul_left_comm, ← mul_assoc] at h₂
  rw [show (1 : ℝ) = rk (⊤ : L.Sub Unit) by simp]
  refine h₂.trans (integral_le_h0 t.left _ _ _ (fun _ => mul_nonneg y.width_pos.le (h0_nonneg q _)) fun r => ?_)
  have r₀ := le_max_right (r + -a) 0; have r₁ := le_max_left (r + -a) 0
  generalize max (r + -a) 0 = u at r₀ r₁ ⊢
  have h₃ : C.V R (x.width + a + u) (y.width + a') ≤ C.V R (x.width + a) (y.width + a') + (y.width + a') * u := by
    have := C.V_le_add o.adj (y.width + a') (le_add_of_nonneg_right r₀ : x.width + a ≤ _)
    rw [C.V_adj o, C.V_adj o, add_sub_cancel_left] at this
    exact this.trans (by gcongr; simp [p', comass_nonneg o.profile])
  have h₄ := integral_le_h0 c.isSubbundlePair_of_cell (f := fun t => C.V R (x.width + a + u) (t + y.width)) (C.V R (x.width + a + u) (y.width + a')) (x.width + a + u) (-a')
    (fun _ => C.V_nonneg o ..) fun t => by
      refine (C.V_mono o o le_rfl le_rfl (w' := y.width + a' + max (t + -a') 0) (by grind)).trans ((C.V_le_add o _ (v' := y.width + a') (by simp)).trans ?_)
      rw [add_sub_cancel_left]; gcongr; simp [add_nonneg p r₀, mass_nonneg o.profile]
  linarith [h _ (add_nonneg p r₀), mul_le_mul_of_nonneg_left (h0_mono q (by linarith : r + x.width ≤ x.width + a + u)) y.width_pos.le,
    mul_le_mul_of_nonneg_left h₃ (sub_nonneg.2 (rk_mono c.le))]

end Cell
end GaussianFoundations.Rules.Compose
end
end

-- CurveSquare/Composition/UpperBound.lean
section
noncomputable section
namespace GaussianFoundations.Rules.Compose
end GaussianFoundations.Rules.Compose
section
open GaussianFoundations GaussianFoundations.Rules GaussianFoundations.Rules.Compose
open Filter MeasureTheory Finset
variable {L : Lin} [World L] {Z : Flow} {C : Square L Z}

theorem GaussianFoundations.Rules.Compose.excess_split₂ {u : Family L → L.Sub Unit} (h : ∀ G H, u (G ∪ H) = u G ⊓ u H) (G P e : Family L) (k : ℕ → Family L) (z : u (P ⊻ k 0) = ⊤) (r : ℕ) :
    exc (u (G ⊻ (e ∪ k r))) (u (P ⊻ (e ∪ k r))) ≤
      exc (u (G ⊻ e)) (u (P ⊻ e)) + ∑ i ∈ range r, exc (u (G ⊻ (e ∪ k r) ∪ P ⊻ (e ∪ k i))) (u (P ⊻ k (i + 1))) := by
  simp only [sups_union_right, h]
  generalize u (G ⊻ k r) = X
  induction r with
  | zero => simpa [z] using excess_mono₃ inf_le_left le_rfl
  | succ r ih =>
    rw [sum_range_succ]; simp only [excess_eq_rank_sub_rank_inf₂] at ih ⊢
    have : rk (u (G ⊻ e) ⊓ X ⊓ (u (P ⊻ e) ⊓ u (P ⊻ k r)) ⊓ u (P ⊻ k (r + 1))) ≤ rk (u (G ⊻ e) ⊓ X ⊓ (u (P ⊻ e) ⊓ u (P ⊻ k (r + 1)))) := rk_mono (by order)
    linarith

variable (C) in
structure GaussianFoundations.Rules.Compose.Setting where
  φ : Z → ℝ
  r : ℕ
  (ψ R : ℕ → Z → ℝ)
  zero : ψ 0 = 0
  mono : Monotone ψ
  fin : C.Fin φ
  fin_ψ (i) : C.Fin (ψ i)
  fin_R (i) : C.Fin (R i)
  lead {F x : GaussianFoundations.Rules.Factor C} (i) : Disjoint F.sites x.sites → x.Γ (F.K φ) ⊓ F.K (ψ i) ≤ F.K (ψ (i + 1)) ⊔ x.K (R i)

variable (C) in
def GaussianFoundations.Rules.Compose.bound (v w e : ℝ) (c : (Z → ℝ) × ℝ × ℝ) : ℝ := C.V c.1 (v + |c.2.1|) (w + |c.2.2|) + e * (v + |c.2.1| + (w + |c.2.2|) + e)

namespace GaussianFoundations.Rules.Compose.Setting
end GaussianFoundations.Rules.Compose.Setting
section
open GaussianFoundations GaussianFoundations.Rules GaussianFoundations.Rules.Compose GaussianFoundations.Rules.Compose.Setting
variable (s : Setting C) (F : GaussianFoundations.Rules.Factor C)

def GaussianFoundations.Rules.Compose.Setting.weight : Option (Fin s.r) → ℝ
  | none => 1 - rk (F.K s.φ)
  | some i => rk (F.K (s.ψ i)) - rk (F.K (s.ψ (i + 1)))

def GaussianFoundations.Rules.Compose.Setting.move : Option (Fin s.r) → (Z → ℝ) × ℝ × ℝ
  | none => (0, ⨍ x, x ∂slopes (F.K s.φ) ⊤, 0)
  | some i => (s.R i, 0, ⨍ x, x ∂slopes (F.K (s.ψ (i + 1))) (F.K (s.ψ i)))

def GaussianFoundations.Rules.Compose.Setting.all (F : ℕ → GaussianFoundations.Rules.Factor C) : ℕ → Family L
  | 0 => {(⊥, ⊥)}
  | n + 1 => two ((F n).K s.φ) ((F n).K (s.ψ s.r)) ⊻ all F n

theorem GaussianFoundations.Rules.Compose.Setting.anti {i j : ℕ} (l : i ≤ j) : F.K (s.ψ j) ≤ F.K (s.ψ i) := F.K_anti (s.fin_ψ i).1.profile (s.fin_ψ j).1.profile (s.mono l)

variable [C.Wide]

theorem GaussianFoundations.Rules.Compose.core_K {φ} (f : C.Fin φ) : Core C F.sites (F.K φ) := ⟨F.alg_K φ, F.bundle_kernel_of_finite f, F.on_K φ⟩

theorem GaussianFoundations.Rules.Compose.Setting.cell (i : ℕ) : Cell C F.sites (two (F.K s.φ) (F.K (s.ψ i))) (F.K (s.ψ (i + 1))) (F.K (s.ψ i)) (s.R i) :=
  ⟨F.countable, .two (core_K F s.fin) (core_K F (s.fin_ψ _)), core_K F (s.fin_ψ _), core_K F (s.fin_ψ _), s.anti F i.le_succ, s.fin_R i,
    fun x _ => by simp [two, meet], fun x d => by simpa [two, meet] using s.lead i d⟩

theorem GaussianFoundations.Rules.Compose.Setting.upper [C.Subadditive] {ε : ℝ} (p : 0 < ε) : ∃ T ≥ 0, ∀ (F' : ℕ → GaussianFoundations.Rules.Factor C) (x y : GaussianFoundations.Rules.Factor C), (∀ j, ∃ g, F.Copy (F' j) g) →
    (Pairwise fun i j => Disjoint (F' i).sites (F' j).sites) → (∀ j, Disjoint (F' j).sites x.sites) → (∀ j, Disjoint (F' j).sites y.sites) →
    Disjoint x.sites y.sites → ∀ (n : ℕ) E, T + n * ε ≤ E → x.width * y.width * (1 - rk (meet x.Γ y.Γ (s.all F' n))) ≤
      (walk (s.weight F) (s.move F))^[n] (bound C x.width y.width E) 0 := by
  obtain ⟨T, T₀, st, st'⟩ := ((eventually_ge_atTop 0).and <| (eventually_steady (integrable_slopes (isSubbundlePair_top (F.bundle_kernel_of_finite s.fin))) p).and <|
    eventually_all.2 fun i : Fin s.r => eventually_steady (integrable_slopes (s.cell F i).isSubbundlePair_of_cell) p).exists
  refine ⟨T, T₀, fun F' x y copy dF dx dy d n E l => ?_⟩
  have E₀ : 0 ≤ E := le_trans (by positivity) l
  have unit (G : Family L) : G ⊻ {(⊥, ⊥)} = G := by simp [show ((⊥, ⊥) : L.Sub Unit × L.Sub Unit) = ⊥ from rfl]
  suffices h : ∀ {S S' G A B B' R a a' e}, Cell C S G B B' R → Core C S' A → Near T A ⊤ a e → Near T B B' a' e → T + e + n * ε ≤ E →
      Disjoint S S' → Disjoint (S ∪ S') x.sites → Disjoint (S ∪ S') y.sites → (∀ j < n, Disjoint (S ∪ S') (F' j).sites) →
      x.width * y.width * exc (meet x.Γ y.Γ (G ⊻ {(A, ⊥)} ⊻ s.all F' n)) (meet x.Γ y.Γ ({(⊥, B)} ⊻ {(A, ⊥)} ⊻ s.all F' n)) ≤
        (1 - rk A) * (rk B' - rk B) * (walk (s.weight F) (s.move F))^[n] (bound C x.width y.width E) (R, a, a') by
    have := h (S' := ∅) .empty (Class.bot _) .top .top (by simpa) (by simp) (by simp) (by simp) (by simp)
    rw [unit, unit, sups_comm {_}, unit] at this; simpa [excess_eq_rank_sub_rank_inf₂, Prod.mk_zero_zero] using this
  clear l
  induction n with
  | zero =>
    intro S S' G A B B' R a a' e c k n n' l dS dx dy _
    have r := sub_nonneg.2 (rk_mono c.le); have r' := sub_nonneg.2 (rk_le_one A); have := x.width_pos; have := y.width_pos
    have h := n.h0_le (isSubbundlePair_top (Core.bundle_of_core k)); have h' := n'.h0_le c.isSubbundlePair_of_cell; have := h0_nonneg c.isSubbundlePair_of_cell (-|a'|)
    simp [abs_of_nonneg T₀] at h h' l
    rw [all, unit, unit]
    refine (c.excess_term_upper_bound k dS dx dy d (a := |a|) (a' := |a'|) (by positivity) (by positivity)).trans ?_
    grw [h.trans (mul_le_mul_of_nonneg_left l r'), h'.trans (mul_le_mul_of_nonneg_left l r)]
    simp only [Function.iterate_zero, id, bound]; linarith
  | succ n ih =>
    intro S S' G A B B' R a a' e c k near near' l dS dx' dy' dj
    obtain ⟨g, copy⟩ := copy n
    have ⟨d₁, d₂⟩ := Set.disjoint_union_left.1 (dj n n.lt_succ_self)
    have l : T + (e + ε) + n * ε ≤ E := by push_cast at l; linarith
    have dj j (l : j < n) := (dj j (l.trans n.lt_succ_self)).union_left (dF l.ne')
    have κ := core_K (F' n) s.fin
    have sp := excess_split₂ (u := fun G => meet x.Γ y.Γ (G ⊻ {(A, ⊥)} ⊻ s.all F' n)) (fun _ _ => by simp only [sups_union_left, meet_union])
      G {(⊥, B)} {((F' n).K s.φ, ⊥)} (fun i => {(⊥, (F' n).K (s.ψ i))}) (by rw [meet_sups]; simp [s.zero]) s.r
    simp only [all, ← sups_assoc, sups_right_comm _ {(A, ⊥)} (two ..)]
    refine (mul_le_mul_of_nonneg_left sp (mul_pos x.width_pos y.width_pos).le).trans ?_
    rw [Function.iterate_succ_apply', walk, Fintype.sum_option, mul_add, mul_add, sum_range, mul_sum, mul_sum]
    refine add_le_add ?_ (sum_le_sum fun i _ => ?_)
    · have t := adds_quot_quot (Core.bundle_of_core k) (Core.bundle_of_core κ) (Core.indep k κ d₂)
      have h := ih c (Class.sup _ (Core.inl k _) (Core.inr κ _)) (near.adds t.symm (by
        rw [copy.K, ← (perm g).map_top, slopes_perm g (isSubbundlePair_top (F.bundle_kernel_of_finite s.fin))]; exact st)) (near'.mono c.le p.le) l (dS.union_right d₁)
      simp only [← Set.union_assoc] at h
      convert h (dx'.union_left (dx n)) (dy'.union_left (dy n)) dj using 1
      · simp only [sups_assoc _ {_} {_}, singleton_sups_singleton, Prod.mk_sup_mk, sup_comm A, sup_bot_eq, bot_sup_eq]
      · rw [(Core.indep k κ d₂).rk_sup]; simp [weight, move, copy.K]; ring
    · have c' := s.cell (F' n) i
      have t := (corner c.isSubbundlePair_of_cell c'.isSubbundlePair_of_cell (Core.on c.core) (Core.on c.core') (On.compl (Core.on c'.core) d₁) (On.compl (Core.on c'.core') d₁)).1
      have h := ih (c.cons c' d₁ κ (core_K _ (s.fin_ψ s.r)) (s.anti _ i.2)) k (near.mono le_top p.le) (near'.adds t.symm (by
        rw [copy.K, copy.K, slopes_perm g (s.cell F i).isSubbundlePair_of_cell]; exact st' i)) l (dS.union_left d₂.symm)
      simp only [Set.union_right_comm S _ S'] at h
      convert h (dx'.union_left (dx n)) (dy'.union_left (dy n)) dj using 1
      · simp only [two, singleton_sups_singleton, Prod.mk_sup_mk, sup_bot_eq]
      · rw [t.rk_eq]; simp [weight, move, copy.K]; ring

end
end
end
end

-- CurveSquare/Composition/LowerBound.lean
section
noncomputable section
namespace GaussianFoundations.Rules.Compose
open Filter Topology Finset
variable {L : Lin} [World L] {Z : Flow} {C : Square L Z} {X' X Q : L.Sub Unit} {q d v η ε : ℝ}

theorem h1_sup_quot (h : IsSubbundlePair X' X) (b : Bdl Q) (i : Indep (X'.prod X) Q) (v : ℝ) : h1 (X' ⊔ Q) (X ⊔ Q) v ≤ (1 - rk Q) * h1 X' X v := by
  have t := (adds_sup_pow h b).symm
  have h₁ := t.h0_le_add 0 v; have h₂ := t.ht_eq; have h₃ := t.rk_eq
  simp [h0_top b] at h₁ h₂ h₃
  linear_combination h₁ - h₂ - v * h₃ - h0_sub_h1 (X' ⊔ Q) (X ⊔ Q) v + (1 - rk Q) * h0_sub_h1 X' X v

theorem h0_sum_le {F : ℕ → L.Sub Unit} (b : ∀ j, Bdl (F j)) (i : Pairwise fun j k => Indep (F j) (F k)) (q₀ : 0 < q) (v₀ : 0 < v)
    (r : ∀ j, 1 - rk (F j) = q) (h : ∀ j, ht (F j) = d) (e : ∀ j, h1 ⊥ (F j) v ≤ η) (n : ℕ) :
    q ^ n * (v + n / q * d) - n / q * (q + d / v) ^ n * η ≤ v - h0 ⊥ ((range n).sup F) v := by
  let F' j := step ⊥ (F j) (-v)
  have s j : IsSubbundlePair (F' j) (F j) := subquotient_step_right (isSubbundlePair_bot (b j)) _
  have d₀ : 0 ≤ d := h 0 ▸ ht_nonneg (b 0); have η₀ := (h1_nonneg (isSubbundlePair_bot (b 0)) v).trans (e 0)
  have S n : IsSubbundlePair ((range n).sup F') ((range n).sup F) :=
    ⟨Class.finsetSup _ fun j _ => (s j).1, Class.finsetSup _ fun j _ => b j, sup_mono_fun fun j _ => (s j).3⟩
  suffices k : 1 - rk ((range n).sup F) = q ^ n ∧ ht ((range n).sup F) = q ^ n * (n / q * d) ∧ h1 ⊥ ((range n).sup F') v ≤ 0 ∧
      h1 ((range n).sup F') ((range n).sup F) v ≤ n / q * (q + d / v) ^ n * η by
    have := h0_sub_h1 ⊥ ((range n).sup F) v; simp only [ht_bot, rk_bot] at this
    linear_combination this - v * k.1 - k.2.1 + k.2.2.1 + k.2.2.2 + h1_subadd (isSubbundlePair_bot (S n).1) (S n) v
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨k₁, k₂, k₃, k₄⟩ := ih
    have i₁ : Indep ((range n).sup F) (F n) := (Apart _).finsetSup fun j m => i (mem_range.1 m).ne
    have i₂ : Indep (((range n).sup F').prod ((range n).sup F)) (F n) :=
      (Apart _).prod ((Apart _).finsetSup fun j m => Indep.step .bot_left (i (mem_range.1 m).ne) (isSubbundlePair_bot (b j)) _) i₁
    simp only [range_add_one, sup_insert, Nat.cast_succ]
    refine ⟨by rw [i₁.symm.rk_sup, k₁, r]; ring, by rw [i₁.symm.ht_sup (b n) (S n).2, k₁, k₂, r, h]; field_simp; ring, ?_, ?_⟩
    · have := h1_sup_sup (isSubbundlePair_bot (s n).1) (isSubbundlePair_bot (S n).1) v
      rw [sup_idem, (slopesGe_step (isSubbundlePair_bot (b n)) (-v)).h1_eq (isSubbundlePair_bot (s n).1) (by simp)] at this; linarith
    · have h₁ := h1_sup_quot (S n) (s n).1 (Indep.step .bot_left i₂.symm (isSubbundlePair_bot (b n)) _).symm v
      have h₂ := h1_sup_quot (s n) (S n).2 ((Apart _).prod (Indep.step .bot_left i₁.symm (isSubbundlePair_bot (b n)) _) i₁.symm) v
      have m := Class.sup _ (s n).1 (S n).2
      have l : 1 - rk (F' n) ≤ q + d / v := by linarith [(le_div_iff₀' v₀).2 (h n ▸ mul_quot_step_le_ht (isSubbundlePair_bot (b n)) v), r n]
      have := h1_nonneg (S n) v
      simp only [sup_comm _ (F' n)] at h₁
      grw [h1_subadd ⟨Class.sup _ (s n).1 (S n).1, m, sup_le_sup_left (S n).3 _⟩ ⟨m, Class.sup _ (b n) (S n).2, sup_le_sup_right (s n).3 _⟩,
        h₁, h₂, k₁, l, k₄, h1_quot_le (isSubbundlePair_bot (s n).1) (s n), e]
      have k : q ^ (n + 1) * η / q ≤ (q + d / v) ^ (n + 1) * η / q := by gcongr; exact le_add_of_nonneg_right (by positivity)
      rw [show q ^ (n + 1) * η / q = q ^ n * η by field_simp; ring] at k
      linear_combination k

namespace Setting
variable (s : Setting C) [C.Wide] {F : ℕ → Factor C}

theorem good_all (d : Pairwise fun i j => Disjoint (F i).sites (F j).sites) (n : ℕ) : Good C ((range n).sup fun j => (F j).sites) (s.all F n) ∧
    ∀ᶠ z in C.generic, frozen z (s.all F n) = (range n).sup fun j => (F j).van (C.graph z (s.ψ s.r)) ⊓ (F j).K s.φ := by
  induction n with
  | zero => exact ⟨.left (Class.bot _), by simp [all]⟩
  | succ n ih =>
    have g := Good.two (core_K (F n) s.fin) (core_K (F n) (s.fin_ψ s.r))
    have d : Disjoint (F n).sites ((range n).sup fun j => (F j).sites) := Finset.disjoint_sup_right.2 fun j m => d (mem_range.1 m).ne'
    simp only [range_add_one, sup_insert, all]
    refine ⟨g.sups ih.1 d, ?_⟩
    filter_upwards [ih.2, g.frozen_sups ih.1 d, (F n).val_K] with z e e' k
    rw [e', e, frozen_two, (k _ (s.fin_ψ _).profile).2, inf_comm]

theorem lower [C.Flat] (e : mass s.φ + mass (s.ψ s.r) = q) (q₀ : 0 < q) (q₁ : q < 1) (v₀ : 0 < v) (p : 0 < ε) (one : ∀ j, (F j).width = 1)
    (dF : Pairwise fun i j => Disjoint (F i).sites (F j).sites) : ∀ᶠ n : ℕ in atTop, ∀ x y : Factor C, x.width = n / q * v →
    (∀ j, Disjoint (F j).sites x.sites) → (∀ j, Disjoint (F j).sites y.sites) → Disjoint x.sites y.sites →
      q ^ n * (n / q) * (v + ((1 - q) * comass s.φ + C.E s.φ) - ε) ≤ x.width * (1 - rk (meet x.Γ y.Γ (s.all F n))) := by
  have b := sub_pos.2 q₁; have o := s.fin.1; have o' := (s.fin_ψ s.r).profile
  have l j : mass s.φ + (1 - q) ≤ (F j).width := by linarith [one j, mass_nonneg o']
  have k j := ((F j).bundle_kernel_inf_truncation s.fin (l j)).1
  have h j : ht ((F j).K s.φ ⊓ (F j).T (mass s.φ + (1 - q))) = (1 - q) * comass s.φ + C.E s.φ := by
    rw [tendsto_nhds_unique (Square.Flat.out s.fin b) ((F j).tendsto_defect o b.le (l j) (k j)), one]; ring
  have d₀ := h 0 ▸ ht_nonneg (k 0)
  generalize (1 - q) * comass s.φ + C.E s.φ = d at *
  filter_upwards [eventually_gt_atTop 0, ((tendsto_h1 (isSubbundlePair_bot (k 0))).comp ((tendsto_natCast_atTop_atTop.atTop_div_const q₀).atTop_mul_const v₀)).eventually_le_const
    (div_pos p (Real.exp_pos (d / v)))] with n n₀ small x y wx dx dy dxy
  obtain ⟨g, fr⟩ := s.good_all dF n
  replace dx := Finset.disjoint_sup_left.2 fun j (_ : j ∈ range n) => dx j; replace dy := Finset.disjoint_sup_left.2 fun j (_ : j ∈ range n) => dy j
  obtain ⟨z, fr, c, dom, val⟩ := (fr.and (g.core_frozen.and (g.val_left dx))).exists
  have h₁ : rk (meet x.Γ y.Γ (s.all F n)) ≤ rk (x.Γ (frozen z (s.all F n))) := le_of_mul_le_mul_left (by
    rw [← g.Γ_left dx dy dxy, y.rk_Γ _ (Core.off (g.core_left x) (dy.union_left dxy)), ← val, (C.val z).rk_eq dom]
    exact h0_bot_le' _ y.width_pos.le) y.width_pos
  have deg j : (F j).width - C.degree (C.graph z (s.ψ s.r)) = mass s.φ + (1 - q) := by rw [C.degree_graph z o', one]; linarith
  generalize C.graph z (s.ψ s.r) = J at *
  have ht' j : Bdl ((F j).van J ⊓ (F j).K s.φ) ∧ ht ((F j).van J ⊓ (F j).K s.φ) = d := by
    simpa [deg, h] using (F j).ht_van_K J o le_rfl (deg j ▸ k j)
  have rk' j : rk ((F j).van J ⊓ (F j).K s.φ) = 1 - q := by
    have := (F j).rk_van_K J o.profile le_rfl; rw [deg, Factor.T_width] at this; simpa [one, q₁.le] using this
  have h₂ := h0_sum_le (fun j => (ht' j).1) (fun i j n => On.indep (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) (dF n)) q₀ x.width_pos (fun j => by simp [rk'])
    (fun j => (ht' j).2) (η := ε / Real.exp (d / v)) (fun j => le_of_eq_of_le (by
      have a := (F j).h0_van_K J o le_rfl x.width; have r := (F 0).rk_excess o b.le (l 0)
      have u := h0_sub_h1 ⊥ ((F j).van J ⊓ (F j).K s.φ) x.width; have u' := h0_sub_h1 ⊥ ((F 0).K s.φ ⊓ (F 0).T (mass s.φ + (1 - q))) x.width
      rw [deg, Factor.T_width, inf_top_eq, ← (F 0).h0_K_T o (l 0)] at a; simp only [one, one_mul] at a r
      rw [rk', (ht' j).2] at u; rw [r, h] at u'; simp only [Function.comp, ← wx]; linarith) small) n
  have h₃ : (q + d / x.width) ^ n ≤ q ^ n * Real.exp (d / v) := calc
    _ = (q * (d / v / n + 1)) ^ n := by rw [wx]; congr 1; field_simp; ring
    _ ≤ (q * Real.exp (d / v / n)) ^ n := by gcongr; exact Real.add_one_le_exp _
    _ = _ := by rw [mul_pow, ← Real.exp_nat_mul]; field_simp
  have := x.width_pos
  grw [h₁, mul_sub x.width, x.rk_Γ _ (Core.off c dx), fr, mul_one, ← h₂, h₃, wx]
  exact le_of_eq (by field_simp)

end Setting
end GaussianFoundations.Rules.Compose
end
end

-- CurveSquare/Composition/Chain.lean
section
noncomputable section
namespace GaussianFoundations.Rules.Compose
open Filter Topology MeasureTheory Finset GaussianFoundations.Flow
variable {L : Lin} [World L] {Z : Flow} {C : Square L Z} {φ φ' ρ β : Z → ℝ} {δ ε : ℝ}

theorem exists_cover (o : IsOpenProfile φ) (b : IsProfile β) (c : Continuous β) (p : 0 < β 1) : ∃ (r : ℕ) (z : ℕ → Z), φ ≤ ∑ i ∈ range r, Z.shift (z i) β := by
  have pos (l : List Z) σ : 0 ≤ (l.map fun z => Z.shift z β σ).sum := List.sum_nonneg (List.forall_mem_map.2 fun _ _ => b.1 _)
  obtain ⟨l, h⟩ : ∃ l : List Z, ∀ σ ∈ tsupport φ, φ σ ≤ (l.map fun z => Z.shift z β σ).sum := by
    refine IsCompact.induction_on (s := tsupport φ) o.compact (by simp) (fun _ _ l => .imp fun _ h σ m => h σ (l m))
      (fun _ _ ⟨l, h⟩ ⟨l', h'⟩ => ⟨l ++ l', fun σ m => ?_⟩) fun z _ => ?_
    · rw [List.map_append, List.sum_append]
      exact m.elim (fun m => le_add_of_le_of_nonneg (h σ m) (pos ..)) fun m => le_add_of_nonneg_of_le (pos ..) (h' σ m)
    · obtain ⟨M, m⟩ := o.bdd
      obtain ⟨n, h⟩ := exists_lt_nsmul p M
      exact ⟨{σ | M < n • β (σ * z⁻¹)}, mem_nhdsWithin_of_mem_nhds ((isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds (by simpa using h)),
        .replicate n z, fun σ h => (m ⟨σ, rfl⟩).trans (by simpa [shift] using h.out.le)⟩
  refine ⟨l.length, (l.getD · 1), fun σ => ?_⟩
  have : φ σ ≤ (l.map fun z => Z.shift z β σ).sum := by
    by_cases m : σ ∈ tsupport φ
    exacts [h σ m, image_eq_zero_of_notMem_tsupport m ▸ pos l σ]
  simpa [sum_range, ← Fin.sum_univ_fun_getElem] using this

theorem exists_near (w : Within ρ φ) (o : IsOpenProfile φ) : ∃ δ > 0, ∀ a b, dist a b ≤ δ → ρ a ≤ φ b := by
  obtain ⟨δ, d, k⟩ := (IsCompact.image (f := fun a => (a, a)) w.1.compact (by fun_prop)).exists_cthickening_subset_open
    (((o.lsc.comp continuous_snd).add (w.2.fst'.neg).lowerSemicontinuous).isOpen_preimage 0) (Set.image_subset_iff.2 fun a m => by simpa using w.lt a m)
  refine ⟨δ, d, fun a b l => ?_⟩
  by_cases m : a ∈ tsupport ρ
  · exact le_of_lt (by simpa using k (Metric.mem_cthickening_of_dist_le (a, b) _ _ _ ⟨a, m, rfl⟩ (by simpa [dist_comm] using l)))
  · exact image_eq_zero_of_notMem_tsupport m ▸ o.1 b

variable [C.Wide] [C.Subadditive]

theorem fin_sum {α : Type*} (s : Finset α) {R : α → Z → ℝ} (h : ∀ i, C.Fin (R i)) : C.Fin (∑ i ∈ s, R i) :=
  sum_induction _ _ (fun _ _ a b => (Square.Subadditive.out a b).1) .zero fun i _ => h i

theorem exists_chain (f : C.Fin φ) (p : 0 < δ) :
    ∃ (r : ℕ) (ψ : ℕ → Z → ℝ) (z : ℕ → Z), ψ 0 = 0 ∧ ψ r = φ ∧ (∀ i, C.Fin (ψ i)) ∧ ∀ i, Thin δ (z i) (ψ (i + 1) - ψ i) := by
  obtain ⟨β, d⟩ := (C.eventually_diagonal p).exists
  obtain ⟨r, z, l⟩ := exists_cover f.1 d.fin.profile d.continuous d.pos
  have k n := (f.lattice (fin_sum (range n) fun i => (d.fin.shift (z i)).1)).2.1
  refine ⟨r, fun n => φ ⊓ ∑ i ∈ range n, Z.shift (z i) β, z, inf_eq_right.2 f.1.1, inf_eq_left.2 l, k, fun i => ?_⟩
  have t := d.thin.shift (z i); rw [one_mul] at t
  refine t.of_le ((k _).profile.sub (k _).profile fun σ => ?_) fun σ => ?_ <;> have := t.1.1 σ <;>
    simp only [sum_range_succ, Pi.sub_apply, Pi.inf_apply, Pi.add_apply] <;> grind

theorem exists_setting (f : C.Fin φ) (f' : C.Fin φ') (p : 0 < ε) : ∃ s : Setting C, s.φ = φ ∧ s.ψ s.r = φ' ∧
    ∑ i ∈ range s.r, (mass (s.ψ (i + 1)) - mass (s.ψ i)) • s.R i ≤ conv (Z.adj φ) φ' ∧ ∀ i, comass φ - ε ≤ mass (s.R i) := by
  obtain ⟨ρ₀, w₀, m, -⟩ := f.1.adj.exists_within p
  obtain ⟨ρ, e, w₁, w⟩ := C.exists_elementary w₀ f.1.adj
  obtain ⟨δ, p, lead⟩ := Factor.leading C (χ := Z.adj ρ) (by simpa using w.adj) f.1
  obtain ⟨δ', p', near⟩ := exists_near w f.1.adj
  obtain ⟨r, ψ, z, e₀, e₁, k, t⟩ := exists_chain f' (lt_min p p')
  refine ⟨⟨φ, r, ψ, fun i => Z.shift (z i) ρ, e₀, monotone_nat_of_le_succ fun i => sub_nonneg.1 (t i).1.1, f, k, fun i => (e.fin.shift _).1, fun i d => ?_⟩,
    rfl, e₁, fun σ => ?_, fun i => by simpa using m.le.trans (mass_mono w₀.1 w.1 (w₁.le w.isOpen))⟩
  · simpa using lead d ((t i).mono inf_le_left) (k i).profile .zero
  · have j i := integrable_conv f.1.adj (t i).1 σ
    rw [show φ' = ∑ i ∈ range r, (ψ (i + 1) - ψ i) by rw [sum_range_sub, e₀, e₁, sub_zero]]
    simp only [conv, Finset.sum_apply, mul_sum, ← mass_sub (k _).profile (k _).profile]
    rw [integral_finsetSum _ fun i _ => j i]
    refine sum_le_sum fun i _ => (integral_mul_const ..).ge.trans (integral_mono ((t i).1.2.mul_const _) (j i) fun y => ?_)
    obtain n | n := eq_or_ne ((ψ (i + 1) - ψ i) y) 0
    · simp only [n]; simp
    · exact (mul_comm ..).trans_le (mul_le_mul_of_nonneg_right (near _ _ (by
        rw [dist_mul_left, dist_inv_inv, dist_comm]; exact ((t i).near n).trans inf_le_right)) ((t i).1.1 y))

end GaussianFoundations.Rules.Compose
end
end

-- CurveSquare/Composition/Main.lean
section
noncomputable section
namespace GaussianFoundations.Rules.Compose
open Filter Topology MeasureTheory Finset GaussianFoundations.Flow
variable {L : Lin} [World L] {Z : Flow} {C : Square L Z} {φ φ' : Z → ℝ} {c q : ℝ} {m M : ℕ} [C.Wide]

variable (C) in
theorem exists_leaves : ∃ (F : Factor C) (F' : ℕ → Factor C), F.width = 1 ∧ (∀ j, ∃ g, F.Copy (F' j) g) ∧ Pairwise fun i j => Disjoint (F' i).sites (F' j).sites := by
  obtain ⟨F, e, k⟩ := Square.Wide.out (C := C) one_pos
  choose G k using k
  obtain ⟨g, c, -⟩ := exists_copies ℕ Set.countable_empty F.countable Set.countable_empty (by simp)
  exact ⟨F, fun j => G (g j), by simpa using e, fun j => ⟨_, k _⟩, by simpa only [(k _).sites] using c.pairwise⟩

namespace Setting
variable (s : Setting C) {F : Factor C}

theorem sum_move : (∑ i, s.weight F i • s.move F i).2 = (ht (F.K s.φ), ht (F.K (s.ψ s.r))) := by
  have e {X Y : L.Sub Unit} (q : IsSubbundlePair X Y) : (rk Y - rk X) * ⨍ x, x ∂slopes X Y = ht X - ht Y := by
    rw [← slopes_univ q, ← integral_slopes q]; exact measure_smul_average ..
  simp only [Fintype.sum_option, weight, move, Prod.smul_mk, smul_eq_mul, fun i => e (s.cell F i).isSubbundlePair_of_cell, Prod.snd_add, Prod.snd_sum, ← prod_mk_sum,
    ← sum_range fun i => ht (F.K (s.ψ (i + 1))) - ht (F.K (s.ψ i)), sum_range_sub fun i => ht (F.K (s.ψ i))]
  simpa [s.zero] using e (isSubbundlePair_top (F.bundle_kernel_of_finite s.fin))

variable (one : F.width = 1) (e : mass s.φ + mass (s.ψ s.r) = q) (q₁ : q < 1)
include one e q₁

theorem weight_eq : s.weight F = fun i => i.elim (mass s.φ) fun i => mass (s.ψ (i + 1)) - mass (s.ψ i) := by
  have r {φ} (f : C.Fin φ) (l : mass φ ≤ 1) : rk (F.K φ) = 1 - mass φ := by simpa [one, l] using F.rk_K f.profile
  have r' {i} (l : i ≤ s.r) := r (s.fin_ψ i) (by linarith [mass_nonneg s.fin.profile, mass_mono (s.fin_ψ _).profile (s.fin_ψ _).profile (s.mono l)])
  ext (_ | i)
  · simp [weight, r s.fin (by linarith [mass_nonneg (s.fin_ψ s.r).profile])]
  · simp [weight, r' i.2, r' i.2.le]

theorem compare [C.Subadditive] [C.Flat] {F' : ℕ → Factor C} (copy : ∀ j, ∃ g, F.Copy (F' j) g) (dF : Pairwise fun i j => Disjoint (F' i).sites (F' j).sites)
    (q₀ : 0 < q) (m₀ : 0 < m) (M₀ : 0 < M) {v w : ℝ} (hv : v = q / m) (hw : w = q * M)
    (near : ∀ᶠ k in 𝓝 (s.weight F), 0 ≤ k → let x := ∑ i, k i • s.move F i; IsOpenProfile x.1 → C.V x.1 (v + |x.2.1|) (w + |x.2.2|) ≤ c) :
    w * (v + ((1 - q) * comass s.φ + C.E s.φ)) ≤ c := by
  have v₀ : 0 < v := by rw [hv]; positivity
  have w₀ : 0 < w := by rw [hw]; positivity
  let x (k : Option (Fin s.r) → ℝ) := ∑ i, k i • s.move F i
  let a k := v + |(x k).2.1|; let a' k := w + |(x k).2.2|
  have ca : Continuous a := by fun_prop
  have ca' : Continuous a' := by fun_prop
  have o {k} (p : 0 ≤ k) : IsOpenProfile (x k).1 := by
    rw [Prod.fst_sum]; exact (fin_sum (C := C) _ fun i => (Square.Fin.smul (by cases i; exacts [.zero, s.fin_R _]) (p i)).1).1
  suffices h : ∀ ε > 0, w * (v + ((1 - q) * comass s.φ + C.E s.φ)) ≤ c + ε * ((a + a') (s.weight F) + 1 + ε) + ε + w * ε from
    ge_of_tendsto (x := 𝓝[>] (0 : ℝ)) ((Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall h)
  intro ε p
  obtain ⟨T, -, upper⟩ := s.upper F (by positivity : 0 < ε / q / 2)
  obtain ⟨K, bdd⟩ := (isCompact_Icc (a := 0) (b := fun _ => q)).bddAbove_image ((ca.add_const ε).mul (ca'.add_const ε)).continuousOn
  have lln := walk_le (p := s.weight F) (f := fun k => bound C v w ε (x k)) (K := K) (c := c + ε * ((a + a') (s.weight F) + 1 + ε)) (s.move F)
    (by rintro (_ | i); exacts [sub_nonneg.2 (rk_le_one _), sub_nonneg.2 (rk_mono (s.cell F i).le)])
    (by simp only [s.weight_eq one e q₁, Fintype.sum_option, Option.elim, ← sum_range fun i => mass (s.ψ (i + 1)) - mass (s.ψ i),
          sum_range_sub fun i => mass (s.ψ i)]; simpa [s.zero]) q₀
    (fun k k₀ e => le_trans (by
      have : C.V (x k).1 (a k) (a' k) ≤ a k * a' k := (C.V_le (o k₀) ..).trans (by
        gcongr <;> exact max_le (by simp [mass_nonneg (o k₀).profile, comass_nonneg (o k₀).profile]) (by positivity))
      show C.V (x k).1 (a k) (a' k) + ε * (a k + a' k + ε) ≤ (a k + ε) * (a' k + ε); linarith)
      (bdd ⟨k, ⟨k₀, fun i => e ▸ single_le_sum (fun i _ => k₀ i) (mem_univ i)⟩, rfl⟩))
    (by filter_upwards [near, ((ca.add ca').tendsto _).eventually_le_const (lt_add_one _)] with k h l k₀
        exact add_le_add (h k₀ (o k₀)) (mul_le_mul_of_nonneg_left (add_le_add_left l _) p.le)) (lt_add_of_pos_right _ p)
  obtain ⟨N, N₀, lln, lower, large⟩ := ((eventually_gt_atTop 0).and <| (tendsto_id.const_mul_atTop' m₀).eventually <| lln.and <|
    (s.lower e q₀ q₁ v₀ p (fun j => (copy j).elim fun _ h => h.width.trans one) dF).and <|
    (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity : 0 < ε / q / 2)).eventually_ge_atTop T).exists
  have cS := Set.countable_iUnion fun j => (F' j).countable
  obtain ⟨X, wx, dx⟩ := C.exists_factor_eq cS N₀
  obtain ⟨Y, wy, dy⟩ := C.exists_factor_eq (cS.union X.countable) (by positivity : 0 < m * N * M)
  simp only [Set.disjoint_union_left, Set.disjoint_iUnion_left, id] at dx dy lln lower large
  replace wx : X.width = (m * N : ℕ) / q * v := by rw [wx, hv]; push_cast; field_simp
  replace wy : Y.width = (m * N : ℕ) / q * w := by rw [wy, hw]; push_cast; field_simp
  have t : 0 < (m * N : ℕ) / q := by positivity
  generalize m * N = n at *
  have h := (upper F' X Y copy dF dx dy.1 dy.2 n (n / q * ε) (by linear_combination large)).trans (lln _ ((n / q) ^ 2) (sq_nonneg _) fun k k₀ => by
    simp only [bound, wx, wy, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_mul, abs_of_pos t, ← mul_add]
    rw [C.V_smul (o k₀) t]; linarith)
  have h' := mul_le_mul_of_nonneg_left (lower X Y wx dx dy.1 dy.2) Y.width_pos.le
  refine le_of_mul_le_mul_left ?_ (by positivity : 0 < q ^ n * (n / q) ^ 2)
  rw [wy] at h h'; linarith

end Setting

variable [C.Subadditive] [C.Flat] (f : C.Fin φ) (f' : C.Fin φ')
include f f'

theorem le_V (e : mass φ + mass φ' = q) (q₀ : 0 < q) (q₁ : q < 1) (m₀ : 0 < m) (M₀ : 0 < M) : q * M * (q / m + ((1 - q) * comass φ + C.E φ)) ≤
    C.V (conv (Z.adj φ) φ') (q / m + ((1 - mass φ) * comass φ + C.E φ)) (q * M + ((1 - mass φ') * comass φ' + C.E φ')) := by
  refine le_of_forall_pos_le_add fun ε p => ?_
  have o := isOpen_conv f.1.adj f'.profile; have mχ := mass_conv f.1.adj f'.profile
  obtain ⟨δ, p, usc⟩ := C.exists_V_le o (q / m + ((1 - mass φ) * comass φ + C.E φ)) (q * M + ((1 - mass φ') * comass φ' + C.E φ')) p
  obtain ⟨s, rfl, rfl, l, big⟩ := exists_setting f f' p
  generalize conv (Z.adj s.φ) (s.ψ s.r) = χ at *
  obtain ⟨F, F', one, copy, dF⟩ := exists_leaves C
  refine s.compare one e q₁ copy dF q₀ m₀ M₀ rfl rfl ?_
  have μ := mass_nonneg f.profile; have μ' := mass_nonneg f'.profile
  have h {φ} (f : C.Fin φ) (l : mass φ ≤ 1) : |ht (F.K φ)| < (1 - mass φ) * comass φ + C.E φ + δ := by
    have := (F.bundle_kernel_inf_truncation f le_rfl).2; rw [Factor.T_width] at this
    exact lt_add_of_le_of_pos (by simpa [one, l, abs_of_nonneg (ht_nonneg (F.bundle_kernel_of_finite f))] using this) p
  have t := Continuous.tendsto' (f := fun k : _ → ℝ => (∑ i, k i • s.move F i).2) (.snd (by fun_prop)) _ _ s.sum_move
  have t' := (Continuous.tendsto (f := fun k : _ → ℝ => ∑ i : Fin s.r, min (k (some i)) (s.weight F i) * mass (s.R i)) (by fun_prop)
    (s.weight F)).eventually_const_le (u := mass χ - δ) (by
      simp only [min_self, s.weight_eq one e q₁, Option.elim, ← sum_range fun i => (mass (s.ψ (i + 1)) - mass (s.ψ i)) * mass (s.R i)]
      refine lt_of_lt_of_le ?_ (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (big i)
        (sub_nonneg.2 (mass_mono (s.fin_ψ _).profile (s.fin_ψ _).profile (s.mono i.le_succ))))
      rw [← sum_mul, sum_range_sub fun i => mass (s.ψ i), s.zero, mχ, mass_adj, mass_zero]; nlinarith)
  filter_upwards [t.fst_nhds.abs.eventually_le_const (h f (by linarith)), t.snd_nhds.abs.eventually_le_const (h f' (by linarith)), t'] with k h₁ h₂ h₃ k₀ x o'
  refine usc _ _ _ o' ?_ (by linarith) (by linarith)
  have pr (i : Fin s.r) := (s.fin_R i).profile.smul (c := min (k i) (s.weight F i)) (le_min (k₀ _) (sub_nonneg.2 (rk_mono (s.cell F i).le)))
  have := mass_mono (.sum (s := univ) fun i _ => pr i) (o'.profile.inf o.profile) (le_inf
    (by simpa [x, Setting.move, Prod.fst_sum] using sum_le_sum fun (i : Fin s.r) _ => smul_le_smul_of_nonneg_right (min_le_left ..) (s.fin_R i).1.1)
    (le_trans (by rw [sum_range, s.weight_eq one e q₁]; exact sum_le_sum fun i _ => smul_le_smul_of_nonneg_right (min_le_right ..) (s.fin_R i).1.1) l))
  rw [mass] at this; simp only [Finset.sum_apply] at this; rw [integral_finsetSum _ fun i _ => (pr i).2] at this
  simp only [← mass.eq_1, mass_smul] at this
  linarith [mass_sup_add_inf o'.profile o.profile]

variable [C.OneWidth]

theorem E_le (e : mass φ + mass φ' = q) (q₀ : 0 < q) (q₁ : q < 1) :
    C.Fin (conv (Z.adj φ) φ') ∧ C.E (conv (Z.adj φ) φ') ≤ ((1 - q) * comass φ + C.E φ) * ((1 - q) * comass φ' + C.E φ') := by
  have o := isOpen_conv f.1.adj f'.profile
  have := sub_pos.2 q₁; have := f.nonneg; have := f'.nonneg; have := comass_nonneg f.profile; have := comass_nonneg f'.profile
  have h {m : ℕ} (m₀ : 0 < m) : ∀ a' ≥ 0, C.defect (conv (Z.adj φ) φ') (q / m + ((1 - q) * comass φ + C.E φ)) a' ≤
      (q / m + ((1 - q) * comass φ + C.E φ)) * ((1 - q) * comass φ' + C.E φ') := fun a' p => by
    obtain ⟨M, M₀, l⟩ := ((eventually_gt_atTop 0).and ((tendsto_natCast_atTop_atTop.const_mul_atTop q₀).eventually_ge_atTop a')).exists
    refine (C.defect_mono o (by positivity) p le_rfl (le_add_of_le_of_nonneg l (by positivity : 0 ≤ (1 - q) * comass φ' + C.E φ'))).trans ?_
    rw [Square.defect, mass_conv f.1.adj f'.profile, comass_conv f.1.adj f'.profile,
      mass_adj, comass_adj, sub_le_comm]
    convert le_V f f' e q₀ q₁ m₀ M₀ using 1
    · ring
    · subst e; congr 1 <;> ring
  have fin := Square.OneWidth.out o (by positivity) (h one_pos)
  exact ⟨fin, ge_of_tendsto (by simpa using ((tendsto_const_div_atTop_nhds_zero_nat q).add_const _).mul_const _) <| (eventually_gt_atTop 0).mono fun m m₀ =>
    le_of_tendsto (Square.Flat.out fin (by positivity)) ((eventually_ge_atTop 0).mono (h m₀))⟩

theorem E_adj_conv (p : 0 < mass φ + mass φ') : C.Fin (conv (Z.adj φ) φ') ∧ C.E (conv (Z.adj φ) φ') ≤ C.E φ * C.E φ' := by
  suffices h : ∀ b > 0, C.Fin (conv (Z.adj φ) φ') ∧ C.E (conv (Z.adj φ) φ') ≤ (b * comass φ + C.E φ) * (b * comass φ' + C.E φ') from
    ⟨(h 1 one_pos).1, ge_of_tendsto (x := 𝓝[>] (0 : ℝ)) ((Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun b p => (h b p).2)⟩
  intro b b₀
  obtain ⟨t, t₀, e⟩ : ∃ t > 0, 1 - t * (mass φ + mass φ') = t * b := ⟨(mass φ + mass φ' + b)⁻¹, by positivity, by field_simp; ring⟩
  obtain ⟨g, h⟩ := f.smul t₀.le; obtain ⟨g', h'⟩ := f'.smul t₀.le
  obtain ⟨fin, l⟩ := E_le (q := t * (mass φ + mass φ')) g g' (by simp [mul_add]) (by positivity) (by linarith [mul_pos t₀ b₀])
  rw [adj_smul, conv_smul] at fin l
  replace fin := inv_smul_smul₀ (mul_pos t₀ t₀).ne' (conv (Z.adj φ) φ') ▸ (fin.smul (by positivity : 0 ≤ (t * t)⁻¹)).1
  rw [(fin.smul (by positivity)).2, h, h', e, comass_smul, comass_smul] at l
  exact ⟨fin, le_of_mul_le_mul_left (by linarith) (pow_pos t₀ 4)⟩

theorem fin_conv : C.Fin (conv φ φ') ∧ C.E (conv φ φ') ≤ C.E φ * C.E φ' := by
  obtain e | p := (mass_nonneg f'.profile).eq_or_lt'
  · have z := (integral_eq_zero_iff_of_nonneg f'.1.1 f'.profile.2).1 e
    rw [show conv φ φ' = 0 from funext fun _ => integral_eq_zero_of_ae (z.mono fun _ => mul_eq_zero_of_right _), Square.E_zero]
    exact ⟨.zero, mul_nonneg f.nonneg f'.nonneg⟩
  · simpa [Square.E_adj f.1] using E_adj_conv f.adj f' (add_pos_of_nonneg_of_pos (mass_nonneg f.profile.adj) p)

instance : C.Composes := ⟨fun f _ f' _ => fin_conv f f'⟩

end GaussianFoundations.Rules.Compose
end
end

-- CurveSquare/Convexity/Sum.lean
section
namespace GaussianFoundations.Rules
open Filter Topology GaussianFoundations.Flow
variable {L : Lin} [World L] {Z : Flow} {C : Square L Z} {F G H : Factor C} {B D : L.Sub Unit} {φ ψ : Z → ℝ} {a c c' h w w' η : ℝ}

structure Square.Below (C : Square L Z) (ψ : Z → ℝ) (a c : ℝ) : Prop where
  isOpen : IsOpenProfile ψ
  le : ∀ a' ≥ 0, C.defect ψ a a' ≤ c

namespace Convex

theorem count_le {M : ℕ} (H : Factor C) (p : 0 ≤ h) (e : M * h = H.width) (b : Bdl B) (o : H.Off B) (c : C.Const D) (o' : On H.sitesᶜ D) :
    h * count M (steps h B) D B ≤ H.width * exc (H.Γ B) D := by
  rw [count, Finset.mul_sum]
  refine (Finset.sum_le_sum fun i m => ?_).trans ((Finset.sum_range_sub (fun i : ℕ => H.width * exc (H.Γ B ⊓ H.T (i * h)) D) M).trans_le ?_)
  · have s := isSubbundlePair_bot b
    have l : i * h ≤ (i + 1 : ℕ) * h := by gcongr; simp
    have k := H.lead (C.reg_step (Class.bot _) o.1 s (-(i * h))) (bundle_step s _) (on_step s (by simp) o.2 _) c o' (by positivity) l
      (by rw [← e]; gcongr; simpa using m)
    rw [(slopesGe_step s _).h1_eq (subquotient_left_step s _) (by simp)] at k
    have t := H.T_mono l; have g := H.Γ_mono (step_le s (-(i * h)))
    rw [steps, inf_eq_right.2 (step_le s _), exc_eq_exc_inf_add_exc (Q := H.Γ B ⊓ H.T ((i + 1 : ℕ) * h)) (X := D ⊔ H.T (i * h)) (by order), le_sub_iff_add_le', mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_left (excess_mono₃ (by order) le_rfl) H.width_pos.le) (le_trans (le_of_eq (by push_cast; ring))
      (k.trans (mul_le_mul_of_nonneg_left (excess_mono₃ (by order) le_rfl) H.width_pos.le)))
  · simp [e, H.width_pos]

variable [C.Wide]

theorem products (d : Disjoint F.sites G.sites) (d₁ : Disjoint F.sites H.sites) (d₂ : Disjoint G.sites H.sites) (o : IsOpenProfile φ) (o' : IsOpenProfile ψ)
    (l : w ≤ F.width) (p : 0 < w') (l' : w' ≤ G.width) (hη : 0 < η) : ∀ᶠ α in C.thin,
      F.width * G.width * (H.width * exc (H.Γ (F.K φ ⊓ F.T w ⊓ (G.K ψ ⊓ G.T w'))) (G.Γ (F.K α))) ≤ mass α * (C.V (φ + ψ) (w + w') H.width + η) := by
  have g := G.width_pos; have h := H.width_pos
  obtain ⟨δ, q, usc⟩ := C.exists_V_le (o.add o') (w + w') H.width (half_pos hη)
  obtain ⟨χ, i, m, -⟩ := o'.exists_within q
  have s := o.add i.isOpen
  replace usc := usc _ (w + w') H.width s (by
    rw [sup_eq_right.2 (add_le_add le_rfl (i.le o')), mass_add o.profile o'.profile, mass_add o.profile i.1]; linarith) (by linarith) (by linarith)
  rw [← C.V_adj s, ← H.h0_K s.adj] at usc
  obtain ⟨δ, q, lead⟩ := Factor.leading C i o'
  filter_upwards [C.eventually_diagonal q, G.jets p l' (div_pos (half_pos hη) h)] with α t ⟨mw, _, jets⟩
  replace lead := lead d₂ t.thin .zero o.adj.profile
  rw [G.K_zero, inf_top_eq, zero_add, shift_one, ← adj_add] at lead
  obtain ⟨A, e⟩ : ∃ A, A = H.K (Z.adj φ) ⊓ H.Γ (G.K ψ) ⊓ G.T w' := ⟨_, rfl⟩
  have off : F.Off A := by rw [e]; (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))
  have swap : H.Γ (F.K φ ⊓ F.T w ⊓ (G.K ψ ⊓ G.T w')) = F.Γ A ⊓ F.T w := by
    simp only [e, Factor.Γ_inf, Factor.symm d₁ o, H.Γ_eq (F.T w), H.Γ_eq (G.T w'), F.Γ_eq (G.T w'), F.Γ_eq (H.Γ (G.K ψ))]; ac_rfl
  have j := G.subq_K_inf_T (G.bundle_kernel_of_finite t.fin) w'
  have k := SmoothingHypothesisPrice.h0_le (A := H.K (Z.adj (φ + χ))) (X := A ⊔ G.K α ⊓ G.T w') C.prices j G.indep G.indep le_sup_right (by order)
    (sup_le (by rw [inf_sup_indep G.indep G.indep]; order) le_sup_left) (-w') (w + w')
  rw [neg_add_cancel_comm_assoc, G.rk_jets t.thin.1 mw l'] at k
  have r : F.width * exc (F.Γ A ⊓ F.T w) (F.Γ (G.K α)) ≤ h0 (G.K α ⊓ G.T w') (A ⊔ G.K α ⊓ G.T w') w := by
    rw [excess_eq_rank_sub_rank_inf₂, inf_right_comm, ← F.Γ_inf, mul_sub, F.rk_Γ_T A l, F.rk_Γ_T (A ⊓ G.K α) l]
    linarith [h0_subadd' (A := A) (isSubbundlePair_bot j.1) bot_le w, h0_bot_mono (inf_le_inf_left A (inf_le_left : G.K α ⊓ G.T w' ≤ _)) (le_refl w)]
  rw [swap, Factor.symm d t.fin.1, t.adj]
  grw [k, jets] at r
  generalize h0 ⊥ (H.K _) _ = v at *
  field_simp at r
  linarith [mul_le_mul_of_nonneg_left usc t.mass_pos.le]

end Convex

open GaussianFoundations.Rules.Convex in
theorem Square.Below.add [C.Wide] (h : C.Below φ a c) (h' : C.Below ψ a c') (p : 0 < a) : C.Below (φ + ψ) (2 * a) (2 * c + 2 * c') := by
  have o := h.1.add h'.1; have q := h.1.profile; have q' := h'.1.profile
  refine ⟨o, fun a' p' => le_of_forall_pos_le_add fun ε hε => ?_⟩
  obtain ⟨F, l⟩ := C.exists_wide (mass φ + a)
  obtain ⟨G, l', d⟩ := C.exists_factor F.countable (mass ψ + a)
  obtain ⟨H, wide, d₁⟩ := C.exists_factor (F.countable.union G.countable) (comass (φ + ψ) + a')
  obtain ⟨d₁, d₂⟩ := Set.disjoint_union_left.1 d₁
  have f := F.width_pos; have g := G.width_pos; have w := H.width_pos
  obtain ⟨η, hη, small⟩ := exists_pos_mul_lt hε (1 + 2 * F.width + 2 * G.width + 3 * H.width)
  obtain ⟨M, mesh, hM⟩ := (((tendsto_const_div_atTop_nhds_zero_nat H.width).eventually_le_const hη).and (eventually_gt_atTop 0)).exists
  obtain ⟨t, pt, mesh, total⟩ : ∃ t, 0 ≤ t ∧ t ≤ η ∧ M * t = H.width := ⟨_, by positivity, mesh, by field_simp⟩
  obtain ⟨α, ⟨n, e⟩, diag, m, upper⟩ := ((C.frequently_thin p).and_eventually ((C.eventually_diagonal one_pos).and ((C.eventually_mass_le hη).and
    (products d d₁ d₂ h.1 h'.1 l (by linarith [mass_nonneg q']) l' hη)))).exists
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (n := n) (by rintro rfl; simp [← e] at p)
  obtain ⟨δ, hδ, near⟩ := exists_pos_mul_lt hη (2 * n)
  obtain ⟨χ, i, mχ, -⟩ := diag.fin.1.exists_within hδ
  have pα := diag.mass_pos
  rw [Nat.cast_succ] at e
  replace mχ : 2 * a - 3 * η ≤ 2 * n * mass χ := by linarith [mul_le_mul_of_nonneg_left mχ.le n.cast_nonneg]
  obtain ⟨b, hb⟩ := F.subbundle_of_defect_le h.1 p.le l h.2
  obtain ⟨b', hb'⟩ := G.subbundle_of_defect_le h'.1 p.le l' h'.2
  have x : Room F (F.K φ ⊓ F.T (mass φ + a)) a := ⟨0, φ, _, q, l, by simp, by simp⟩
  have y : Room G (G.K ψ ⊓ G.T (mass ψ + a)) a := ⟨0, ψ, _, q', l', by simp, by simp⟩
  generalize F.K φ ⊓ F.T _ = X at *
  generalize G.K ψ ⊓ G.T _ = Y at *
  have k {F : Factor C} {X} (x : Room F X a) (b : Bdl X) i : C.Alg (steps t X i) ∧ On F.sites (steps t X i) :=
    ⟨reg_alg (C.reg_step (Class.bot _) (C.alg_reg x.alg) (isSubbundlePair_bot b) _), on_step (isSubbundlePair_bot b) (by simp) x.on _⟩
  obtain ⟨z, lower⟩ := (stairs M (2 * n) ⟨d, k x b, k y b', steps_inf b b' (On.indep x.on y.on d)⟩ diag.fin.1 diag.adj i
    (x.mono (by push_cast; linarith)) (y.mono (by push_cast; linarith))).exists
  grw [cost_defect_mono₂ M _ (inf_le_left : X ⊓ F.van (C.graph z α) ≤ X)] at lower
  grw [← count_le H pt total (Bdl.inf b b') ⟨C.alg_reg (Class.inf _ x.alg y.alg), Class.inf _ (On.compl x.on d₁.symm) (On.compl y.on d₂.symm)⟩
    (G.const_Γ (F.K α)) (by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_)))] at upper
  have main : H.width * (2 * n * mass χ) - 2 * F.width * (t * cost M (steps t X) X) - 2 * G.width * (t * cost M (steps t Y) Y) ≤
      C.V (φ + ψ) (mass φ + a + (mass ψ + a)) H.width + η :=
    le_of_mul_le_mul_left (by push_cast at lower; linear_combination t * lower + upper - mass α * 2 * n * mass χ * total) pα
  grw [cost_riemannSum_le_height_add M b pt, cost_riemannSum_le_height_add M b' pt, mesh, mesh, ← mχ] at main
  refine (C.defect_mono o (by positivity) p' le_rfl (le_sub_iff_add_le'.2 wide)).trans ?_
  rw [defect, add_sub_cancel, mass_add q q', comass_add q q', two_mul a, add_add_add_comm]; linarith

end GaussianFoundations.Rules
end

-- CurveSquare/Convexity/Main.lean
section
namespace GaussianFoundations.Rules.Square
open Filter Topology MeasureTheory Function GaussianFoundations.Flow GaussianFoundations.Rules.Convex
open scoped Pointwise
variable {L : Lin} [World L] {Z : Flow} {C : Square L Z} {ρ φ ψ : Z → ℝ} {a c c' t : ℝ}

theorem Below.mono (h : C.Below ψ a c) (l : c ≤ c') : C.Below ψ a c' := ⟨h.1, fun a' p => (h.2 a' p).trans l⟩
theorem Fin.below (h : C.Fin ψ) (p : 0 ≤ a) : C.Below ψ a (C.E ψ) := ⟨h.1, fun _ => h.defect_le p⟩

variable [C.Wide]

theorem fin_of_below (h : ∀ a > 0, C.Below ψ a c) : C.Fin ψ ∧ C.E ψ ≤ c :=
  fin_of_defect (h 1 one_pos).1 fun a p a' p' =>
    have h := h (a + 1) (by positivity)
    (defect_mono h.1 p p' (by simp) le_rfl).trans (h.2 a' p')

theorem Below.smul (h : C.Below ψ a c) (p : 0 < t) : C.Below (t • ψ) (t * a) (t ^ 2 * c) :=
  ⟨h.1.smul p.le, fun a' _ => by rw [← mul_div_cancel₀ a' p.ne', defect_smul h.1 p]; gcongr; exact h.2 _ (by positivity)⟩

theorem Below.shift (h : C.Below ψ a c) (u : Z) : C.Below (Z.shift u ψ) a (Z.exp u * c) :=
  have p := Z.exp_pos u
  ⟨h.1.shift u, fun a' _ => by rw [← mul_div_cancel₀ a' p.ne', defect_shift h.1]; gcongr; exact h.2 _ (by positivity)⟩

theorem Below.of_approx {K : Set Z} (k : IsCompact K) (o : IsOpenProfile ψ) (h : ∀ ε > 0, ∃ φ, C.Below φ a c ∧ support φ ⊆ K ∧ Z.dist₁ φ ψ ≤ ε) :
    C.Below ψ a c := by
  choose f b s d using fun n : ℕ => h (1 / (n + 1)) (by positivity)
  have t := squeeze_zero (fun _ => dist₁_nonneg) d tendsto_one_div_add_atTop_nhds_zero_nat
  exact ⟨o, fun a' p => defect_le_of_tendsto o (.of_forall fun n => ⟨(b n).1, (b n).2 a' p⟩) t
    (tendsto_comass k o.profile (.of_forall fun n => ⟨(b n).1.profile, s n⟩) t)⟩

variable (C) in
theorem convex_below (p : 0 < a) (c : ℝ) : Convex ℝ {ψ | C.Below ψ a c} := by
  intro φ h ψ h' s t hs ht e
  have k (n : ℕ) : ∀ k : ℕ, k ≤ 2 ^ n → C.Below (φ + (k / 2 ^ n : ℝ) • (ψ - φ)) a c := by
    induction n with
    | zero => rintro (_ | _ | k) l <;> simp_all
    | succ n ih =>
      intro k l
      obtain ⟨i, j, hi, hj, rfl⟩ : ∃ i j, i ≤ 2 ^ n ∧ j ≤ 2 ^ n ∧ i + j = k := ⟨k / 2, k - k / 2, by omega⟩
      convert ((ih i hi).add (ih j hj) p).smul one_half_pos using 1
      exacts [by push_cast; module, by ring, by ring]
  refine Below.of_approx (IsCompact.union h.1.4 h'.1.4) ((h.1.smul hs).add (h'.1.smul ht)) fun ε hε => ?_
  have := ((((tendsto_nat_floor_mul_div_atTop ht).comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).sub_const t).abs.mul_const (Z.dist₁ ψ φ))
  obtain ⟨n, hn⟩ := (this.eventually_le_const (u := ε) (by simpa)).exists
  refine ⟨_, k n ⌊t * 2 ^ n⌋₊ (Nat.floor_le_of_le (by simp; linarith)), support_subset_iff'.2 fun σ m => ?_, le_of_eq_of_le ?_ hn⟩
  · simp [image_eq_zero_of_notMem_tsupport (mt Or.inl m), image_eq_zero_of_notMem_tsupport (mt Or.inr m)]
  · simp only [dist₁, ← integral_const_mul, ← abs_mul, eq_sub_of_add_eq e]
    congr; ext σ; congr 1; simp; ring

instance subadditive : C.Subadditive where
  out {φ ψ} h h' := by
    have unit {ψ s} (h : C.Fin ψ) (l : √(C.E ψ) < s) : 0 < s ∧ ∀ a > 0, C.Below (s⁻¹ • ψ) a 1 := by
      have p := (Real.sqrt_nonneg _).trans_lt l
      obtain ⟨f, e⟩ := h.smul (inv_pos.2 p).le
      exact ⟨p, fun a q => (f.below q.le).mono (by rw [e, inv_pow]; exact inv_mul_le_one_of_le₀ (Real.lt_sq_of_sqrt_lt l).le (sq_nonneg s))⟩
    have k {s t} (l : √(C.E φ) < s) (l' : √(C.E ψ) < t) : C.Fin (φ + ψ) ∧ √(C.E (φ + ψ)) ≤ s + t := by
      obtain ⟨p, x⟩ := unit h l; obtain ⟨q, y⟩ := unit h' l'
      obtain ⟨f, e⟩ := fin_of_below fun a r => C.convex_below r 1 (x a r) (y a r)
        (by positivity : 0 ≤ s / (s + t)) (by positivity : 0 ≤ t / (s + t)) (by field_simp)
      replace f := f.smul (add_pos p q).le
      rw [show (s + t) • ((s / (s + t)) • s⁻¹ • φ + (t / (s + t)) • t⁻¹ • ψ) = φ + ψ by match_scalars <;> field_simp] at f
      exact ⟨f.1, Real.sqrt_le_iff.2 ⟨by positivity, f.2.trans_le (mul_le_of_le_one_right (sq_nonneg _) e)⟩⟩
    exact ⟨(k (lt_add_one _) (lt_add_one _)).1, le_add_of_forall_lt fun s l t l' => (k l l').2⟩

theorem below_conv (o : IsOpenProfile ψ) (r : IsOpenProfile ρ) (one : mass ρ = 1) (p : 0 < a) (h : ∀ z ∈ tsupport ρ, C.Below (Z.shift z ψ) a c) :
    C.Below (conv ψ ρ) a c := by
  refine .of_approx (IsCompact.mul o.4 r.4) (isOpen_conv o r.profile) fun ε hε => ?_
  obtain ⟨δ, hδ, near⟩ := conv_near o.profile hε
  let S := {φ | C.Below φ a c} ∩ {φ | support φ ⊆ tsupport ψ * tsupport ρ}
  have convex : Convex ℝ S := (C.convex_below p c).inter fun φ h χ h' s t _ _ _ =>
    (support_add ..).trans (Set.union_subset ((support_const_smul_subset s φ).trans h) ((support_const_smul_subset t χ).trans h'))
  have mem z (m : z ∈ tsupport ρ) : Z.shift z ψ ∈ S := ⟨h z m, fun σ n => ⟨_, subset_tsupport ψ n, z, m, inv_mul_cancel_right σ z⟩⟩
  suffices ∃ φ ∈ S, Z.dist₁ (conv ψ ρ) (mass ρ • φ) ≤ ε * mass ρ from this.imp fun φ k => ⟨k.1.1, k.1.2, by simpa [one, dist₁_comm] using k.2⟩
  refine thin_induction r hδ (fun ρ => ∃ φ ∈ S, Z.dist₁ (conv ψ ρ) (mass ρ • φ) ≤ ε * mass ρ) ?_ fun α β z m q thin ⟨φ, s, d⟩ => ?_
  · obtain ⟨z, n⟩ := exists_ne_zero_of_integral_ne_zero (one.trans_ne one_ne_zero)
    exact ⟨_, mem z (subset_tsupport _ n), by simp [dist₁, conv]⟩
  obtain ⟨χ, s', e⟩ := convex.exists_mem_add_smul_eq s (mem z m) (mass_nonneg q) (mass_nonneg thin.1)
  have := dist₁_sum_le .univ (f := ![conv ψ α, conv ψ β]) (g := ![mass α • φ, mass β • Z.shift z ψ])
    (Fin.forall_fin_two.2 ⟨(isOpen_conv o q).profile.2, (isOpen_conv o thin.1).profile.2⟩)
    (Fin.forall_fin_two.2 ⟨s.1.1.profile.2.smul (mass α), (o.profile.shift z).2.smul (mass β)⟩)
  refine ⟨χ, s', ?_⟩
  rw [mass_add q thin.1, e, conv_add o q thin.1, mul_add]
  exact le_trans (by simpa using this) (add_le_add d (near z β thin.1 fun _ => thin.3))

theorem Fin.conv_open (f : C.Fin ψ) (r : IsOpenProfile ρ) : C.Fin (conv ψ ρ) := by
  obtain e | p := (mass_nonneg r.profile).eq_or_lt'
  · convert Fin.zero (C := C)
    exact funext fun z => integral_eq_zero_of_ae (((integral_eq_zero_iff_of_nonneg r.1 r.profile.2).1 e).mono fun y e => by simp [e])
  obtain ⟨m, hm⟩ := r.4.bddAbove_image Z.continuous_exp.continuousOn
  have k := fin_of_below fun a q => below_conv f.1 (r.smul (inv_pos.2 p).le) (by simp [p.ne']) q fun z s =>
    ((f.below q.le).shift z).mono (mul_le_mul_of_nonneg_right (hm ⟨z, closure_mono (support_const_smul_subset _ ρ) s, rfl⟩) f.nonneg)
  simpa [conv_smul, p.ne'] using (k.1.smul p.le).1

instance oneWidth [C.Flat] : C.OneWidth where
  out {ψ a c} o p h := by
    have ball := isCompact_closedBall (1 : Z) 1
    obtain ⟨m, hm⟩ := ball.bddAbove_image (Z.continuous_exp.mul_const c).continuousOn
    refine (fin_of_below (c := m) fun b q => .of_approx (IsCompact.mul o.4 ball) o fun ε hε => ?_).1
    obtain ⟨δ, hδ, near⟩ := conv_near o.profile hε
    obtain ⟨χ, fin, one, small⟩ : ∃ χ, C.Fin χ ∧ mass χ = 1 ∧ ∀ σ, χ σ ≠ 0 → dist σ 1 ≤ δ ∧ dist σ 1 ≤ 1 := by
      obtain ⟨χ, bump, pr, co, s, one, near⟩ := C.exists_bump (lt_min hδ one_pos)
      have p := mass_pos pr co one
      exact ⟨(mass χ)⁻¹ • χ, by simpa using (Elementary.bump 1 bump pr co s (inv_pos.2 p)).fin, by simp [p.ne'],
        fun σ n => le_min_iff.1 (near σ (right_ne_zero_of_mul n))⟩
    have s : support χ ⊆ Metric.closedBall 1 1 := fun σ n => (small σ n).2
    have f : C.Fin (conv ψ χ) := by simpa [adj_conv] using (fin.adj.conv_open o.adj).adj
    have k := below_conv o fin.1 one p fun z n => (Below.shift ⟨o, h⟩ z).mono (hm ⟨z, closure_minimal s ball.isClosed n, rfl⟩)
    exact ⟨_, (f.below q.le).mono (le_of_tendsto (Flat.out f p) ((eventually_ge_atTop 0).mono k.2)), support_conv.trans (Set.mul_subset_mul_left s),
      by simpa [one] using near 1 χ fin.profile fun σ n => (small σ n).1⟩

end GaussianFoundations.Rules.Square
end

-- CurveSquare/WidthIndependence/Main.lean
section
noncomputable section
namespace GaussianFoundations.Rules.Flatness
open Sheaf Filter Topology GaussianFoundations.Flow
variable {L : Lin} [World L] {Z : Flow} {C : Square L Z} {F G : Factor C} {X : L.Sub Unit} {ψ : Z → ℝ} {a c d d' m ε η : ℝ}

theorem Ample.ideal {A A' N P U : L.Sub Unit} (h : Ample G F.sites P N A (2 * η * ε)) (h' : Ample G F.sites P N A' (2 * η * ε))
    (p : On G.sites P) (d : Disjoint G.sites F.sites) (x : Neutral X) (l : A ≤ X) (u : Cut F U a) (z : X ⊓ U = ⊥) (t : U ⊔ N = ⊤)
    (e : 1 - rk N = ε) (hε : 0 < ε) (r : G.width * (1 - rk P) ≤ c + η) (k : ε * c ≤ height (lat N A)) (k' : ε * c ≤ height (lat N A')) :
    len (lat N A') (lat N A) ≤ 10 * η * ε ∧
      ∃ g, Sheaf.Apart (lat N A) (move g (lat N A)) ∧ ε * height (lat N A) - height (lat N A ⊔ move g (lat N A)) ≤ 5 * η * ε ^ 2 := by
  obtain ⟨g, f, o⟩ := exists_copy G.countable F.countable (F.countable.union G.countable) d
  rw [Set.disjoint_union_left] at o
  have gap {A'} (h' : Ample G F.sites P N A' (2 * η * ε)) (k : ε * c ≤ height (lat N A')) :
      ε * height (lat N A) - height (lat N A ⊔ move g (lat N A')) ≤ 5 * η * ε ^ 2 := by
    have := h.colength (h'.copy p f) p o.1 d o.2 x l u.const u.on_sites z t
    rw [← move_lat, height_move, Emb.rk_eq, e] at this
    linear_combination this + ε * k + ε ^ 2 * r
  have n := C.const_neutral h.const
  have i := lies_lat h.on_const h.on_bundle
  have j {A'} (h' : Ample G F.sites P N A' (2 * η * ε)) := Lies.compl (lies_lat (h'.copy p f).on_const (h'.copy p f).on_bundle) o.1
  refine ⟨le_of_mul_le_mul_left ?_ hε, g, by rw [move_lat]; exact Lies.apart_compl i (j h), gap h k⟩
  have := len_le_gaps (I := lat N A) (I' := lat _ (perm g A)) (J := lat _ (perm g A')) n ((neutral_perm g).2 n) le_sup_right le_sup_right le_sup_right
    h.sat (h.copy p f).sat h.on_const (On.compl (h.copy p f).on_const o.1) i (j h) (j h')
  rw [← move_lat, ← move_lat, len_move, height_move, Emb.rk_eq, e] at this
  linarith [gap h k, gap h' k']

variable [C.Wide]

theorem exists_cuts (f : C.Fin ψ) (p : 0 < a) (l : mass ψ + 2 * a ≤ F.width) : ∃ X X₁ X₂ U, Cut F X (mass ψ + 2 * a) ∧ Cut F X₁ (mass ψ + a) ∧
    Cut F X₂ (mass ψ + a) ∧ Cut F U (F.width - (mass ψ + a)) ∧ X₁ ⊓ U = ⊥ ∧ F.K ψ ⊓ X₁ ⊔ F.K ψ ⊓ X₂ = F.K ψ ⊓ X := by
  have div {c} (p : 0 < c) : ∃ J, C.degree J = c := by
    obtain ⟨α, ⟨n, e⟩, d⟩ := ((C.frequently_thin p).and_eventually (C.eventually_diagonal one_pos)).exists
    exact ⟨n • C.graph C.neBot.nonempty.some α, by simp [C.degree_graph _ d.thin.1, e]⟩
  obtain ⟨J, e⟩ := div p
  obtain ⟨J', e'⟩ := div (add_pos_of_nonneg_of_pos (mass_nonneg f.profile) p)
  have k : mass ψ + a ≤ mass ψ + 2 * a := by linarith
  have t {w} (l : w ≤ F.width) : Cut F (F.T w) w := ⟨0, w, l, by simp⟩
  have x : Cut F (F.van J ⊓ F.T (mass ψ + 2 * a)) (mass ψ + a) := ⟨J, _, l, rfl, by linarith⟩
  refine ⟨_, _, _, F.van J', t l, t (k.trans l), x, ⟨J', _, le_rfl, by simp [F.T_width, e']⟩,
    Cut.eq_bot ⟨J', _, k.trans l, inf_comm .., rfl⟩ (by linarith), F.eq_of_le (by have := F.T_mono k; order) ?_⟩
  have r := rk_sup_add_inf (F.K ψ ⊓ F.T (mass ψ + a)) (F.K ψ ⊓ (F.van J ⊓ F.T (mass ψ + 2 * a)))
  rw [← inf_inf_distrib_left, inf_left_comm (F.T _), inf_of_le_left (F.T_mono k)] at r
  linear_combination ((t l).kernel f (2 * a) (by positivity)).1 - ((t (k.trans l)).kernel f a p.le).1 - (x.kernel f a p.le).1 - F.width * r +
    (Cut.kernel ⟨J, _, k.trans l, rfl, rfl⟩ f 0 le_rfl (by linarith)).1

theorem Cut.sup_eq_top {N : L.Sub Unit} (h : Cut F N (F.width - m)) (r : F.width * rk (X ⊓ N) = F.width * rk X - m) : X ⊔ N = ⊤ :=
  F.eq_of_le le_top <| by
    rw [rk_top, Nat.card_unique, Nat.cast_one]
    linear_combination (le_max_left ..).trans h.rk_eq.ge + r - F.width * rk_sup_add_inf X N

theorem General.lattice {N} (g : General F N m X (mass ψ + a)) (t : General F N m ⊤ F.width) (f : C.Fin ψ) (p : 0 < a) (l : m ≤ a) (k : ℕ) :
    F.K ψ ⊓ X ⊔ N k = ⊤ ∧ F.width * height (lat (N k) (F.K ψ ⊓ X)) = m * comass ψ + energy C ψ a - energy C ψ (a - m) := by
  obtain ⟨r, h, -⟩ := g.cut.kernel f a p.le
  obtain ⟨r', h', -⟩ := (g.one k).kernel f (a - m) (sub_nonneg.2 l)
  refine ⟨(t.point k).sup_eq_top (by rw [inf_assoc, r, r']), ?_⟩
  rw [height_lat (C.const_neutral (t.point k).const) (Bdl.inf (F.bundle_kernel_of_finite f) (C.subbundle_of_const g.cut.const)), inf_assoc]
  linarith

theorem tangent_sub_le (f : C.Fin ψ) (p : 0 < a) (T : Tangent (energy C ψ) a d) (T' : Tangent (energy C ψ) (2 * a) d')
    (l : mass ψ + 2 * a ≤ F.width) {κ : ℝ} (hκ : 2 * F.width * κ = a) (hη : 0 < η) : κ * (d - d' - 12 * η) ≤ 5 * η := by
  have W := F.width_pos
  have μ := mass_nonneg f.profile
  obtain ⟨G, P, t, ht, o, alg, oP, lP, hP, rP, hG⟩ := exists_step f F p T hη
  have V := G.width_pos
  obtain ⟨X, X₁, X₂, U, x, x₁, x₂, u, z, s⟩ := exists_cuts f p l
  obtain ⟨τ, hτ, -, near⟩ := T'.near hη
  obtain ⟨δ, hδ, val⟩ := F.values alg (On.compl oP o) (η / F.width / G.width) (by positivity)
  obtain ⟨α, ⟨n, hn⟩, α₁, αδ, αt, ατ, αa⟩ := ((C.frequently_thin p).and_eventually <| (C.eventually_diagonal one_pos).and <|
    (C.eventually_diagonal hδ).and <| (C.eventually_mass_le ht).and <| (C.eventually_mass_le hτ).and (C.eventually_mass_le p)).exists
  have top : Cut F ⊤ F.width := ⟨0, _, le_rfl, by simp [F.T_width]⟩
  obtain ⟨y, top, x, x₁, x₂, u, hy⟩ := ((top.general α₁.1).and <| (x.general α₁.1).and <| (x₁.general α₁.1).and <| (x₂.general α₁.1).and <|
    (u.general α₁.1).and (eventually_value (F := F) alg oP α₁.1.1)).exists
  generalize point F α y = N at *
  have m := α₁.mass_pos
  obtain ⟨ε, hε, e⟩ : ∃ ε > 0, mass α = F.width * ε := ⟨mass α / F.width, by positivity, by field_simp⟩
  have neutral k := C.const_neutral (top.point k).const
  have bdl {X w} (x : General F N (mass α) X w) := Bdl.inf (F.bundle_kernel_of_finite f) (C.subbundle_of_const x.cut.const)
  have κ₀ : 0 < κ := by nlinarith only [hκ, p, W]
  have few := tendsto_zeros (A := F.K ψ ⊓ X₁) (n := ⌈1 / ε⌉₊) (t := κ * ε) neutral
    (fun s h => by simpa using (top s).eq_bot (by rw [h, e]; linear_combination F.width * (div_le_iff₀ hε).1 (Nat.le_ceil (1 / ε))))
    (lt_of_mul_lt_mul_left (by
      have := (lt_div_iff₀ hε).1 (sub_lt_iff_lt_add.2 (Nat.ceil_lt_add_one (a := 1 / ε) (by positivity)))
      have h : F.width * ε ≤ F.width := by linarith
      linear_combination F.width * κ * this + κ * h + hκ - (x₁.cut.kernel f a p.le).1) W.le)
    (sheaf (F.K ψ ⊓ X₁) ⊔ sheaf (F.K ψ ⊓ X₂))
  obtain ⟨k, h₁, h₂, few⟩ := ((x₁.eventually_h1 top f m hn hG).and <| (x₂.eventually_h1 top f m hn hG).and (few.eventually_le_const (mul_pos hη hε))).exists
  obtain ⟨Q, oQ, rQ, hQ⟩ := hy k
  rw [← rQ] at hP rP
  have r : 1 - rk (N k) = ε := mul_left_cancel₀ W.ne' (by linarith [(top.point k).rk_eq.trans (max_eq_left (by linarith))])
  have ample {X} (x : General F N (mass α) X (mass ψ + a)) (h : F.width * h1 (F.K ψ ⊓ X ⊓ N k) (F.K ψ ⊓ X) (G.width / 2) ≤ η * mass α) :
      Ample G F.sites Q (N k) (F.K ψ ⊓ X) (2 * η * ε) := by
    refine ⟨(top.point k).const, (top.point k).on_sites, Class.inf _ (F.reg_K ψ) (C.const_reg x.cut.const), bdl x, Class.inf _ (F.on_K ψ) x.cut.on_sites,
      (x.lattice top f p αa k).1, le_of_mul_le_mul_left ?_ W⟩
    have := (x.excess_value_le₂ top f o ⟨C.alg_reg alg, On.compl oP o⟩ lP oQ (hP _ αt) k).trans (hQ.trans_le (val α αδ.1))
    rw [div_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at this
    linear_combination this + h + 2 * η * e
  have col {X} (x : General F N (mass α) X (mass ψ + a)) : ε * (comass ψ + d) ≤ height (lat (N k) (F.K ψ ⊓ X)) :=
    le_of_mul_le_mul_left (by linear_combination T.le (sub_nonneg.2 αa) - (x.lattice top f p αa k).2 - (comass ψ + d) * e) W
  have col' : height (lat (N k) (F.K ψ ⊓ X)) ≤ ε * (comass ψ + d' + η) :=
    le_of_mul_le_mul_left (by linear_combination near _ m ατ + (x.lattice top f (by positivity) (by linarith) k).2 + (comass ψ + d' + η) * e) W
  obtain ⟨close, g, apart, gap⟩ := (ample x₁ h₁).ideal (ample x₂ h₂) oQ o.symm (C.const_neutral x₁.cut.const) inf_le_right u.cut z
    ((top.point k).sup_eq_top (by rw [u.cut.rk_eq, (u.one k).rk_eq, max_eq_left, max_eq_left] <;> linarith)) r hε rP (col x₁) (col x₂)
  have h := len_le_zeros (t := κ * ε) (neutral k) (bdl x₁) (ample x₁ h₁).span (le_sup_left (b := sheaf (F.K ψ ⊓ X₂))) apart (by positivity)
    (r ▸ mul_le_of_le_one_left (r ▸ hε.le) (by nlinarith only [hκ, l, μ, W]))
  rw [Hom.map_sup, sat_sheaf (bdl x₁), sat_sheaf (bdl x₂), s, r, sup_sup_distrib_right, sup_comm, ← lat, ← lat] at h
  rw [len] at close
  refine le_of_mul_le_mul_left ?_ (pow_pos hε 2)
  linear_combination h + gap + κ * ε * (few + close + col' + col x₁)

theorem tangent_le (f : C.Fin ψ) (p : 0 < a) (T : Tangent (energy C ψ) a d) (T' : Tangent (energy C ψ) (2 * a) d') : d ≤ d' := by
  obtain ⟨F, l⟩ := C.exists_wide (mass ψ + 2 * a)
  have := F.width_pos
  obtain ⟨κ, hκ, e⟩ : ∃ κ > 0, 2 * F.width * κ = a := ⟨a / (2 * F.width), by positivity, by field_simp⟩
  refine le_of_mul_le_mul_left (le_of_forall_pos_le_add fun δ hδ => ?_) hκ
  obtain ⟨η, hη, rfl⟩ : ∃ η > 0, (12 * κ + 5) * η = δ := ⟨δ / (12 * κ + 5), by positivity, by field_simp⟩
  linarith [tangent_sub_le f p T T' l e hη]

theorem tangent_nonpos (f : C.Fin ψ) (p : 0 < a) (T : Tangent (energy C ψ) a d) : d ≤ 0 := by
  have h (n : ℕ) : 2 ^ n * (a * d) ≤ C.E ψ - energy C ψ 0 := by
    induction n generalizing a d with
    | zero => linarith [T.le le_rfl, le_of_tendsto (tendsto_energy f p.le) ((eventually_ge_atTop 0).mono fun _ => f.defect_le p.le)]
    | succ n ih =>
      obtain ⟨d', T'⟩ := exists_tangent (concave_energy f) (mul_pos two_pos p)
      linear_combination ih (mul_pos two_pos p) T' + 2 ^ n * 2 * a * tangent_le f p T T'
  by_contra! hd
  obtain ⟨n, k⟩ := pow_unbounded_of_one_lt ((C.E ψ - energy C ψ 0) / (a * d)) one_lt_two
  exact (h n).not_gt ((div_lt_iff₀ (by positivity)).1 k)

instance instFlat : C.Flat where
  out {ψ a} f p := by
    have t := tendsto_energy f p.le
    obtain ⟨d, T⟩ := exists_tangent (concave_energy f) p
    convert t
    refine (C.E_le fun b hb v hv => ?_).antisymm (le_of_tendsto t ((eventually_ge_atTop 0).mono fun _ => f.defect_le p.le))
    have q : 0 ≤ a + b := by positivity
    linear_combination T.le q + b * tangent_nonpos f p T +
      ge_of_tendsto (tendsto_energy f q) ((eventually_ge_atTop v).mono fun _ => C.defect_mono f.1 hb hv (by linarith))

end GaussianFoundations.Rules.Flatness
end
end

-- Zeros/Crossings/MovingCrossings.lean
section
noncomputable section
namespace GaussianFoundations.Cross
open Filter Topology Rules Square Sheaf
variable {L : Lin} [World L] [Sheaves L] {Z : Flow} {C : Square L Z} {X : L.Sub Unit} {I J : L.Sheaf Unit} {w ε : ℝ} {S : Set Site}
  {A B₁ B₂ B' P' P : Z → ℝ}

theorem len_sup_sheaf (S : Set Site) (b : Bdl X) (s : sat I ≤ sat J) (i : Lies S I := by (repeat' first | (with_reducible first | assumption | apply Class.inf | apply Class.sup) | ((with_reducible apply lies_sheaf); (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))))) (j : Lies S J := by (repeat' first | (with_reducible first | assumption | apply Class.inf | apply Class.sup) | ((with_reducible apply lies_sheaf); (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))))) (o : On Sᶜ X := by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) :
    Sheaf.len I (J ⊔ sheaf X) = (1 - rk X) * Sheaf.len I J := by
  rw [Sheaf.len, Sheaf.len, ← sup_assoc, height_sup_sheaf (Lies.apart_compl j (lies_sheaf o)) b,
    height_sup_sheaf (Lies.apart_compl (Class.sup _ i j) (lies_sheaf o)) b, Hom.map_sup, sup_eq_right.2 s]; ring

theorem len_inf_sheaf (S : Set Site) (b : Bdl X) (s : sat I ≤ sat J) (i : Lies Sᶜ I := by (repeat' first | (with_reducible first | assumption | apply Class.inf | apply Class.sup) | ((with_reducible apply lies_sheaf); (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))))) (j : Lies Sᶜ J := by (repeat' first | (with_reducible first | assumption | apply Class.inf | apply Class.sup) | ((with_reducible apply lies_sheaf); (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))))) (o : On S X := by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) :
    Sheaf.len (I ⊓ sheaf X) J = rk X * Sheaf.len I J := by
  rw [len_eq, len_eq, inf_right_comm, height_inf_sheaf (Lies.apart_compl (lies_sheaf o) i).symm b,
    height_inf_sheaf (Lies.apart_compl (lies_sheaf o) (Class.inf _ i j)).symm b, Hom.map_inf, inf_eq_left.2 s]; ring

theorem len_sheaf (S : Set Site) (b : Bdl X) (s : sat J = ⊤) (j : Lies S J := by (repeat' first | (with_reducible first | assumption | apply Class.inf | apply Class.sup) | ((with_reducible apply lies_sheaf); (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))))) (o : On Sᶜ X := by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) :
    Sheaf.len (sheaf X) J = rk X * height J := by
  simpa using len_inf_sheaf (I := ⊤) (J := J) Sᶜ b (by simp [s]) (Class.top _) (by rwa [compl_compl]) o

theorem sup_inf_sheaf (S : Set Site) (I J : L.Sheaf Unit) (X : L.Sub Unit) (i : Lies S I := by (repeat' first | (with_reducible first | assumption | apply Class.inf | apply Class.sup) | ((with_reducible apply lies_sheaf); (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))))) (j : Lies S J := by (repeat' first | (with_reducible first | assumption | apply Class.inf | apply Class.sup) | ((with_reducible apply lies_sheaf); (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))))) (o : On Sᶜ X := by (repeat' first | (with_reducible first | assumption | exact Class.top _ | exact Class.bot _ | apply Factor.Off.mk | apply Class.inf | apply Class.sup | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | (apply Class.inter; intro) | exact Factor.alg_K .. | exact Factor.reg_K .. | exact subbundle_peak .. | apply Square.reg_peak | apply on_peak | apply Factor.on_T' | apply Factor.on_K' | apply Factor.on_van' | apply Factor.on_Γ | apply Square.alg_tr | exact Set.Subset.refl _ | exact Set.subset_union_left | exact Set.subset_union_right | (apply Disjoint.subset_compl_left; assumption) | (apply Disjoint.subset_compl_right; assumption) | (apply Factor.Off.reg; assumption) | (apply Factor.Off.on; assumption) | (apply_assumption -exfalso <;> assumption)) | (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption) | (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption))) | ((with_reducible show Bdl _); refine Neutral.bdl ?_; (first | (with_reducible first | assumption | exact Factor.neutral_T .. | exact Factor.neutral_Γ .. | exact Factor.neutral_van ..) | (refine Square.const_neutral ‹_› ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)))) | ((with_reducible show Square.Alg _ _); refine Square.const_alg _ ?_; (with_reducible first | assumption | exact Factor.const_T .. | exact Factor.const_Γ .. | exact Factor.const_van .. | apply_assumption -exfalso <;> assumption)) | ((with_reducible show Square.Reg _ _); refine Square.alg_reg _ ?_))) :
    (I ⊔ J) ⊓ sheaf X = I ⊓ sheaf X ⊔ J ⊓ sheaf X := by
  have a := Lies.apart_compl i (lies_sheaf o); have b := Lies.apart_compl j (lies_sheaf o)
  rw [← mul_sheaf a, ← mul_sheaf b, ← mul_sheaf (a.sup_left b), a.sup_mul b]

variable (C) in
structure Crossing (A B₁ B₂ : Z → ℝ) : Prop where
  twist : C.Fin A
  left : C.Fin B₁
  right : C.Fin B₂
  disjoint : B₁ ⊓ B₂ = 0

abbrev cr (F : GaussianFoundations.Rules.Factor C) (A B₁ B₂ : Z → ℝ) (w : ℝ) : L.Sheaf Unit := sheaf (F.K (A + B₁) ⊓ F.T w) ⊔ sheaf (F.K (A + B₂) ⊓ F.T w)

variable [C.Wide] [C.Subadditive] [C.Flat]

namespace Crossing
variable (h : Crossing C A B₁ B₂) (F : GaussianFoundations.Rules.Factor C)
include h

theorem fin₁ : C.Fin (A + B₁) := fin_add h.1 h.2
theorem fin₂ : C.Fin (A + B₂) := fin_add h.1 h.3
theorem fin : C.Fin (A + B₁ + B₂) := fin_add h.fin₁ h.3

theorem sup_eq : (A + B₁) ⊔ (A + B₂) = A + B₁ + B₂ := funext fun z => by have := congrFun h.4 z; simp at this ⊢; grind
theorem inf_eq : (A + B₁) ⊓ (A + B₂) = A := by rw [← add_inf, h.4, add_zero]

theorem masses : 0 ≤ mass A ∧ mass A ≤ mass (A + B₁) ∧ mass A ≤ mass (A + B₂) ∧ mass (A + B₁ + B₂) + mass A = mass (A + B₁) + mass (A + B₂) := by
  rw [mass_add h.fin₁.profile h.3.profile, mass_add h.1.profile h.2.profile, mass_add h.1.profile h.3.profile]
  exact ⟨mass_nonneg h.1.profile, by linarith [mass_nonneg h.2.profile], by linarith [mass_nonneg h.3.profile], by ring⟩

theorem adj : Crossing C (Z.adj A) (Z.adj B₁) (Z.adj B₂) := ⟨h.1.adj, h.2.adj, h.3.adj, funext fun z => by
  have : min (B₁ z⁻¹) (B₂ z⁻¹) = 0 := congrFun h.4 z⁻¹
  simp [Flow.adj, ← mul_min_of_nonneg _ _ (inv_pos.2 (Z.exp_pos z)).le, this]⟩

theorem inf_K (w) : F.K (A + B₁) ⊓ F.T w ⊓ (F.K (A + B₂) ⊓ F.T w) = F.K (A + B₁ + B₂) ⊓ F.T w := by
  rw [← inf_inf_distrib_right, ← F.K_sup h.fin₁.profile h.fin₂.profile, h.sup_eq]

theorem sup_K (m : mass (A + B₁ + B₂) < w) (l : w ≤ F.width) : F.K (A + B₁) ⊓ F.T w ⊔ F.K (A + B₂) ⊓ F.T w = F.K A ⊓ F.T w := by
  refine F.eq_of_le (sup_le (inf_le_inf_right _ (F.K_anti h.1.profile h.fin₁.profile (le_add_of_nonneg_right h.2.1.1)))
    (inf_le_inf_right _ (F.K_anti h.1.profile h.fin₂.profile (le_add_of_nonneg_right h.3.1.1)))) ?_
  have e := congrArg (F.width * ·) (rk_sup_add_inf (F.K (A + B₁) ⊓ F.T w) (F.K (A + B₂) ⊓ F.T w))
  obtain ⟨-, _, _, _⟩ := h.masses
  simp only [h.inf_K, mul_add, F.rk_K_T h.fin.profile l, F.rk_K_T h.fin₁.profile l, F.rk_K_T h.fin₂.profile l, F.rk_K_T h.1.profile l] at e ⊢
  iterate 3 rw [max_eq_left (sub_nonneg.2 (by linarith))] at e
  rw [max_eq_left (sub_nonneg.2 (by linarith))]; linarith

theorem sup_K' (m : mass (A + B₁ + B₂) < F.width) : F.K (A + B₁) ⊔ F.K (A + B₂) = F.K A := by simpa [F.T_width] using h.sup_K F m le_rfl

theorem saturation_crossing (m : mass (A + B₁ + B₂) < w) (l : w ≤ F.width) : sat (cr F A B₁ B₂ w) = F.K A ⊓ F.T w := by
  rw [Hom.map_sup, sat_sheaf (F.bundle_kernel_inf_truncation h.fin₁ l).1, sat_sheaf (F.bundle_kernel_inf_truncation h.fin₂ l).1, h.sup_K F m l]

theorem length_crossing (m : mass (A + B₁ + B₂) < w) (l : w ≤ F.width) :
    F.width * Sheaf.len (sheaf (F.K A ⊓ F.T w)) (cr F A B₁ B₂ w) = C.cross A B₁ B₂ := by
  obtain ⟨-, _, _, _⟩ := h.masses
  rw [len_of_ge (le_sheaf (F.bundle_kernel_inf_truncation h.1 l).1 (h.saturation_crossing F m l).le), height_sheaf_sup (F.bundle_kernel_inf_truncation h.fin₁ l).1 (F.bundle_kernel_inf_truncation h.fin₂ l).1, h.inf_K,
    height_sheaf (F.bundle_kernel_inf_truncation h.1 l).1, mul_sub, mul_sub, mul_add, ht_K_T F h.fin m l, ht_K_T F h.fin₁ (by linarith) l,
    ht_K_T F h.fin₂ (by linarith) l, ht_K_T F h.1 (by linarith) l]
  simp only [cross, mass_add, comass_add, h.fin₁.profile, h.1.profile, h.2.profile, h.3.profile]; ring

theorem onto (m : mass (A + B₁ + B₂) < w) (l : w ≤ F.width) :
    sheaf (F.K A) ≤ sheaf (F.K A ⊓ F.T w) ⊔ (sheaf (F.K (A + B₁)) ⊔ sheaf (F.K (A + B₂))) := by
  obtain ⟨_, _, _, _⟩ := h.masses
  have s : sat (sheaf (F.K A)) ≤ sat (sheaf (F.K A ⊓ F.T w) ⊔ (sheaf (F.K (A + B₁)) ⊔ sheaf (F.K (A + B₂)))) := by
    simp [F.bundle_kernel_of_finite h.1, F.bundle_kernel_of_finite h.fin₁, F.bundle_kernel_of_finite h.fin₂, h.sup_K' F (m.trans_le l)]
  refine le_of_len_le s (nonpos_of_mul_nonpos_right ?_ F.width_pos)
  rw [← add_zero (0 : ℝ)]
  refine le_of_tendsto_of_tendsto (((Sec.of C (F.bundle_kernel_of_finite h.1)).len ((Sec.of C (F.bundle_kernel_inf_truncation h.1 l).1).sup
    ((Sec.of C (F.bundle_kernel_of_finite h.fin₁)).sup (Sec.of C (F.bundle_kernel_of_finite h.fin₂)))) s).const_mul _)
    ((tendsto_h1_adj (w := w) h.fin₁ (by linarith)).add (tendsto_h1_adj (w := w) h.fin₂ (by linarith))) ?_
  filter_upwards [wide_disjoint F.countable, wide_gt (mass (Z.adj A + Z.adj B₁ + Z.adj B₂))] with G d m'
  have := generate (w := w) F (G.bundle_kernel_of_finite h.adj.fin₁) (G.bundle_kernel_of_finite h.adj.fin₂) (by linarith) l
  rw [h.adj.sup_K' G m', ← adj_add, ← adj_add] at this
  rw [G.Γ_inf, G.Γ_eq (F.T w), Factor.symm d h.1.1, Factor.symm d h.fin₁.1, Factor.symm d h.fin₂.1]
  linarith [mul_le_mul_of_nonneg_left this G.width_pos.le]

variable (b' : C.Fin B') (p' : C.Fin P') (p : C.Fin P) (f₁ : Fits C.box P' B' B₁) (f₂ : Fits C.box P P' (Z.adj B₂))
include b' p' p f₁ f₂

theorem move (H : GaussianFoundations.Rules.Factor C) (m : mass (A + B₁ + B₂) < w) (hε : 0 < ε) : ∀ᶠ F in wide C,
    F.width * Sheaf.len (sheaf (H.K P ⊓ (F.K A ⊓ F.T w))) (sheaf (F.K (A + B₁)) ⊔ sheaf (F.K (A + B₂)) ⊔ sheaf (H.K B')) ≤ ε := by
  obtain ⟨_, _, _, _⟩ := h.masses
  have small {P ψ w} (p : C.Fin P) (f : C.Fin ψ) (m : mass ψ < w) : ∀ᶠ v in atTop, w * h1 ⊥ (H.K P) (v / 2) + gap C ψ w (v / 2) ≤ ε / 3 :=
    ((((tendsto_h1 (isSubbundlePair_bot₂ (H.bundle_kernel_of_finite p))).const_mul w).add (tendsto_gap f m)).comp (tendsto_id.atTop_div_const two_pos)).eventually
      (ge_mem_nhds (by simpa))
  obtain ⟨v, lt, e₁, e₂⟩ := ((eventually_gt_atTop (comass (A + B₂))).and ((small (w := w) p h.fin₁ (by linarith)).and (small (w := w) p h.fin₂ (by linarith)))).exists
  filter_upwards [wide_disjoint H.countable, wide_gt w, tendsto_width.eventually (small (w := v) p' h.fin₂.adj (by simpa))] with F d l e₃
  have bd {A} (f : C.Fin A) : Bdl (H.K P ⊓ (F.K A ⊓ F.T w)) := Class.inf _ (H.bundle_kernel_of_finite p) (F.bundle_kernel_inf_truncation f l.le).1
  have bs := Class.sup _ (H.bundle_kernel_of_finite b') (F.bundle_kernel_of_finite h.fin₁)
  rw [sup_comm, ← sup_assoc, ← sheaf_sup_indep H.indep (H.bundle_kernel_of_finite b') (F.bundle_kernel_of_finite h.fin₁)]
  refine le_of_tendsto (((Sec.of C (bd h.1)).len ((Sec.of C bs).sup (Sec.of C (F.bundle_kernel_of_finite h.fin₂))) ?_).const_mul _) ?_
  · rw [Hom.map_sup, sat_sheaf (bd h.1), sat_sheaf bs, sat_sheaf (F.bundle_kernel_of_finite h.fin₂), sup_assoc, h.sup_K' F (m.trans l)]; order
  filter_upwards [wide_disjoint F.countable, wide_disjoint H.countable, wide_gt v] with G d₁ d₂ l'
  have g := generate G (bd h.fin₁) (bd h.fin₂) ((comass_nonneg h.fin₂.profile).trans lt.le) l'.le
  rw [← Indep.inf_sup H.indep H.indep, h.sup_K F m l.le] at g
  have t := turn d₁ d₂ d h.1 h.fin₂ h.3.profile p p' le_rfl f₂ lt l'.le
  have tri : F.Γ (H.K P') ⊓ G.Γ (F.K A) ≤ G.Γ (H.K B' ⊔ F.K (A + B₁)) := by
    rw [← G.Γ_eq (F.Γ (H.K P')), ← G.Γ_inf]
    exact G.Γ_mono (by simpa using Factor.triangle d p'.1 b'.profile h.2.profile f₁ .zero h.1.profile)
  have key {X T U a b D K Y₁ Y₂ : L.Sub Unit} (h₁ : X ≤ U) (h₂ : U ≤ K) (h₃ : a ≤ Y₁) (h₄ : b ≤ Y₂) (h₅ : Y₂ ≤ K) (h₆ : D ⊓ K ≤ Y₁) :
      exc X (Y₁ ⊔ Y₂) ≤ exc X (X ⊓ T ⊔ (a ⊔ b)) + exc (U ⊓ T) (D ⊔ Y₂) := by
    refine (excess_triangle₄ _ (X ⊓ T ⊔ (a ⊔ b)) _).trans (add_le_add le_rfl ?_)
    grw [excess_sup_le₂, excess_eq_zero₂.2 (sup_le_sup h₃ h₄), add_zero, excess_mono₃ (inf_le_inf_right _ h₁) le_rfl, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]
    refine sub_le_sub_left (rk_mono (le_inf inf_le_left ?_)) _
    grw [inf_le_left (a := U), h₂, inf_comm, sup_comm, sup_inf_assoc_of_le _ h₅, h₆, sup_comm]
  have := F.width_pos; have := G.width_pos
  grw [key (T := G.T v) (U := G.Γ (H.K P ⊓ F.K A)) (a := G.Γ (H.K P ⊓ (F.K (A + B₁) ⊓ F.T w))) (b := G.Γ (H.K P ⊓ (F.K (A + B₂) ⊓ F.T w)))
    (X := G.Γ (H.K P ⊓ (F.K A ⊓ F.T w))) (Y₂ := G.Γ (F.K (A + B₂))) (G.Γ_mono (by order)) (G.Γ_mono inf_le_right) (G.Γ_mono (by order))
    (G.Γ_mono (by order)) (G.Γ_mono (le_sup_right.trans (h.sup_K' F (m.trans l)).le)) tri]
  linarith [mul_le_mul_of_nonneg_left g F.width_pos.le, h1_inf_K_T F h.fin₁ (by linarith) l.le (H.bundle_kernel_of_finite p) v, h1_inf_K_T F h.fin₂ (by linarith) l.le (H.bundle_kernel_of_finite p) v]

theorem le_len (H : GaussianFoundations.Rules.Factor C) (m : mass (A + B₁ + B₂) < w) (hε : 0 < ε) : ∀ᶠ F in wide C, (1 - rk (H.K B')) * C.cross A B₁ B₂ ≤
    F.width * Sheaf.len (sheaf (F.K A ⊓ F.T w)) (cr F A B₁ B₂ w ⊔ (sheaf (H.K B') ⊔ sheaf (H.K P))) + ε := by
  filter_upwards [h.move b' p' p f₁ f₂ H m hε, wide_disjoint H.countable, wide_gt w] with F e d l
  have bk := (F.bundle_kernel_inf_truncation h.1 l.le).1
  have c := h.length_crossing F (m.trans l) le_rfl; have s := h.saturation_crossing F (m.trans l) le_rfl
  simp only [cr, F.T_width, inf_top_eq] at c s
  rw [sheaf_inf (H.bundle_kernel_of_finite p) bk] at e
  have o := h.onto F m l.le
  have e₃ := len_sup_sheaf (I := sheaf (F.K A ⊓ F.T w)) F.sites (H.bundle_kernel_of_finite b') ((sat_sheaf_le _).trans (inf_le_left.trans s.ge))
  have dis := sup_inf_sheaf H.sites (sheaf (H.K B')) (sheaf (H.K P)) (F.K A ⊓ F.T w)
  have gk := le_sheaf bk (h.saturation_crossing F m l.le).le
  have gg : cr F A B₁ B₂ w ≤ sheaf (F.K (A + B₁)) ⊔ sheaf (F.K (A + B₂)) :=
    sup_le_sup (sheaf_mono (F.bundle_kernel_of_finite h.fin₁) inf_le_left) (sheaf_mono (F.bundle_kernel_of_finite h.fin₂) inf_le_left)
  have kk := sheaf_mono (F.bundle_kernel_of_finite h.1) (inf_le_left (b := F.T w))
  have sg := ((h.saturation_crossing F m l.le).trans (sat_sheaf bk).symm).ge
  generalize sheaf (F.K (A + B₁)) ⊔ sheaf (F.K (A + B₂)) = G, sheaf (F.K A ⊓ F.T w) = k, cr F A B₁ B₂ w = g,
    sheaf (H.K B') = b, sheaf (H.K P) = p at *
  have e₂ := len_sup_eq k (p ⊓ k) (G ⊔ b)
  rw [sup_eq_left.2 inf_le_right, e₃, ← len_sup_self, le_antisymm (sup_le_sup_right kk G) (sup_le o le_sup_right), len_sup_self] at e₂
  have e₁ : Sheaf.len k (p ⊓ k ⊔ (G ⊔ b)) ≤ Sheaf.len k (g ⊔ (b ⊔ p)) := by
    rw [← len_self_inf k (g ⊔ _), inf_comm k, sup_inf_assoc_of_le _ gk, dis]
    exact len_mono le_rfl (by order) (sg.trans (Lax.mono _ le_sup_left))
  rw [← c]; linarith [mul_le_mul_of_nonneg_left e₁ F.width_pos.le, congrArg (F.width * ·) e₂]

end GaussianFoundations.Cross.Crossing
end
end

