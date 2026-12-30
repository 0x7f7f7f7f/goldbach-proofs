import Conjectures.Bsd.PortErStripZeroFree.L028
import Conjectures.Bsd.PortErStripZeroFree.L037
import Conjectures.Bsd.PortErStripZeroFree.L040
import Conjectures.Bsd.PortErStripZeroFree.L046

/-
Adapted from https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451
Original author anonymous. Licensed under Apache-2.0. See LICENSE.
Adapted for version 4.36.0 with explicit derivations and reorganized source files.
Paths below are relative to GaussianModel/Foundations.
-/

-- Places/Orders/Formula.lean
section
noncomputable section
namespace GaussianFoundations.Places.Proof
open Lin.Sub Sheaf Filter Topology Set MeasureTheory ProbabilityTheory
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] {m : ℕ}

inductive Formula (I : Fin m → L.Sheaf Unit) : Finset (Fin m) → L.Sheaf Unit → ((Fin m → ℝ≥0∞) → ℝ≥0∞) → Prop
  | term {s k} : k ∈ s → Formula I s (I k) (· k)
  | top {s} : Formula I s ⊤ fun _ => 0
  | bot {s} : Formula I s ⊥ fun _ => ∞
  | sup {s F G φ ψ} : Formula I s F φ → Formula I s G ψ → Formula I s (F ⊔ G) fun e => min (φ e) (ψ e)
  | inf {s F G φ ψ} : Formula I s F φ → Formula I s G ψ → Formula I s (F ⊓ G) fun e => max (φ e) (ψ e)
  | mul {s t F G φ ψ} : Disjoint s t → Formula I s F φ → Formula I t G ψ → Formula I (s ∪ t) (F * G) fun e => φ e + ψ e

variable {I : Fin m → L.Sheaf Unit} {S : Fin m → Set Site} {s : Finset (Fin m)} {F : L.Sheaf Unit} {φ : (Fin m → ℝ≥0∞) → ℝ≥0∞} {v : Spot (Lim (Lat L))}

theorem exists_chain {α : Type*} [Fintype α] {S : Set Site} {R : α → Set Site} {Y : α → ℕ → L.Sheaf Unit} (l : Lies S F) (u : ∀ i, Ambient (R i) (Y i))
    (d : Pairwise fun i j => Disjoint (R i) (R j)) (e : ∀ i, Disjoint S (R i)) {i τ b}
    (h : ∃ P, Fills (S ∪ R i) P (Y i) τ ∧ KillsAt v b P (fun n => Y i n * F) (Y i)) :
    ∃ P, Fills (S ∪ ⋃ i, R i) P (fun n => ∏ i, Y i n) τ ∧ KillsAt v b P (fun n => (∏ i, Y i n) * F) fun n => ∏ i, Y i n := by
  classical
  obtain ⟨P, f, k⟩ := h
  have w := Ambient.prod u d (.erase .univ i)
  have o : Disjoint (⋃ j ∈ Finset.univ.erase i, R j) (S ∪ R i) := disjoint_iUnion₂_left.2 fun j h => (e j).symm.union_right (d (Finset.ne_of_mem_erase h))
  have y : Ambient (S ∪ R i) (Y i) := fun n => (u i n).imp_left Lies.inr
  have k := k.mul (.self (U := fun n => ∏ j ∈ .erase .univ i, Y j n) fun _ => le_rfl) fun n => Lies.apart
    ((Lies _).prod ((Lies _).prod (Lies.mul (y n).1 (Lies.inl l)) (f.lies n)) (y n).1) ((Lies _).prod ((Lies _).prod (w n).1 (w n).1) (w n).1) o.symm
  have f := f.mul y w o
  have c n := Finset.mul_prod_erase _ (Y · n) (Finset.mem_univ i)
  simp only [mul_right_comm _ F, c, add_zero] at k f
  exact ⟨_, f.mono (fun _ => by simp only [mem_union, mem_iUnion]; grind) le_rfl, k⟩

theorem exists_chains (l : ∀ k, Lies (S k) (I k)) (d : Pairwise fun a b => Disjoint (S a) (S b)) (B : Finset ℝ≥0∞) {c : ℝ} (q : c ∈ Ioo 0 1) (v) :
    ∃ (S : Fin m → Set Site) (U : Fin m → ℕ → L.Sheaf Unit), (Pairwise fun a b => Disjoint (S a) (S b)) ∧ ∀ k, Lies (S k) (I k) ∧ Ambient (S k) (U k) ∧
      (∀ n j, Sheaf.Apart (U k n) (I j)) ∧ ∀ i : B, ∃ P, Fills (S k) P (U k) (c * (law (I k) v).real (Iic i.1)) ∧ KillsAt v i.1 P (fun n => U k n * I k) (U k) := by
  choose z h using fun a : Fin m × B => exists_part (I a.1) v a.2.1 q
  choose Y X e t _ using fun a : (Fin m × B) × ℕ => ((z a.1).seq a.2).exists_rep (⊤ : L.Sheaf Unit)
  obtain ⟨A, a, i⟩ := exists_lies_family I
  obtain ⟨T, b, j⟩ := exists_lies_family (Sum.elim Y X)
  obtain ⟨g, p, o⟩ := exists_copies (Fin m × B) countable_empty b a (by simp)
  have y a n : Lies (g a '' T) (move (g a) (Y (a, n))) := Lies.image (j (.inl _)) _
  have x a n : Lies (g a '' T) (move (g a) (X (a, n))) := Lies.image (j (.inr _)) _
  have u k (i : B) : Ambient (g (k, i) '' T) fun n => move (g (k, i)) (Y ((k, i), n)) := fun n => ⟨y _ n, ((t _).move _).lo.pos⟩
  have w k := p.pairwise.comp_of_injective (Prod.mk_right_injective k)
  refine ⟨fun k => S k ∩ A ∪ ⋃ i, g (k, i) '' T, fun k n => ∏ i, move (g (k, i)) (Y ((k, i), n)), fun k k' n => ?_, fun k =>
    ⟨Lies.inl (Lies.inter (l k) (i k)), fun n => (Ambient.prod (u k) (w k) .univ n).imp_left fun h => Lies.inr (by simpa using h),
      fun n j => .prod_left fun _ _ => Lies.apart (y ..) (i j) (o _).symm, fun b =>
      exists_chain (Lies.inter (l k) (i k)) (u k) (w k) (fun _ => (o _).mono_left inter_subset_right) (i := b) <|
        h (k, b) _ _ (fun n => move (g (k, b)) (X ((k, b), n))) (Lies.inl (Lies.inter (l k) (i k))) fun n => ⟨(lat_move ..).trans (e _), (t _).move _,
          Lies.inr (y ..), Lies.inr (x ..), Lies.apart (y ..) (i k) (o _).symm, Lies.apart (x ..) (i k) (o _).symm⟩⟩⟩
  simp only [disjoint_union_left, disjoint_union_right, disjoint_iUnion_left, disjoint_iUnion_right]
  exact ⟨⟨(d n).mono inter_subset_left inter_subset_left, fun _ => (o _).symm.mono_right inter_subset_right⟩,
    fun _ => ⟨(o _).mono_left inter_subset_right, fun _ => p.pairwise (by simp [n])⟩⟩

theorem eq_of_tail_le {G : L.Sheaf Unit} {v : L.Place} {μ ν : Measure ℝ≥0∞} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ a, tail (F ⊔ G) v a ≤ μ.real (Ioi (.ofReal a))) (k : ∀ a, tail (F ⊓ G) v a ≤ ν.real (Ioi (.ofReal a)))
    (e : ∀ a, μ.real (Ioi (.ofReal a)) + ν.real (Ioi (.ofReal a)) = tail F v a + tail G v a) : law (F ⊔ G) v = μ ∧ law (F ⊓ G) v = ν := by
  have t := (tail_add_eq_iff v).2 fun a => (lenTo_sup_add_inf F G v a).antisymm <| by
    simp only [lenTo, ← integral_add (integrableOn_sub_tail ..) (integrableOn_sub_tail ..)]
    exact integral_mono ((integrableOn_sub_tail ..).add (integrableOn_sub_tail ..)) ((integrableOn_sub_tail ..).add (integrableOn_sub_tail ..))
      fun a => by dsimp only; linarith [h a, k a, e a]
  constructor <;> exact ext_of_real_Ioi (by simp) fun a _ => show tail _ v a = _ by linarith [h a, k a, e a, t a]

namespace Formula
variable (h : Formula I s F φ)
include h

theorem continuous : Continuous φ := by induction h <;> fun_prop

theorem mono {e e'} (l : ∀ k ∈ s, e k ≤ e' k) : φ e ≤ φ e' := by
  induction h with
  | term h => exact l _ h
  | top | bot => rfl
  | sup _ _ a b => exact min_le_min (a l) (b l)
  | inf _ _ a b => exact max_le_max (a l) (b l)
  | mul _ _ _ a b => rw [Finset.forall_mem_union] at l; exact add_le_add (a l.1) (b l.2)

theorem factors : ∃ g : (s → ℝ≥0∞) → ℝ≥0∞, Measurable g ∧ φ = g ∘ fun e k => e k :=
  ⟨φ ∘ Function.updateFinset (0 : Fin m → ℝ≥0∞) s, h.continuous.measurable.comp measurable_updateFinset,
    funext fun _ => by apply le_antisymm <;> exact h.mono fun k m => by simp [Function.updateFinset, m]⟩

variable (l : ∀ k, Lies (S k) (I k))
include l

theorem lies : Lies (⋃ k ∈ s, S k) F := by
  induction h with
  | term h => exact Lies.mono (l _) (subset_iUnion₂ (s := fun k _ => S k) _ h)
  | top | bot => simp
  | sup | inf => (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))
  | mul _ _ _ a b => rw [Finset.set_biUnion_union]; exact Lies.mul (Lies.inl a) (Lies.inr b)

variable (d : Pairwise fun a b => Disjoint (S a) (S b))
include d

omit h l in
theorem disjoint {t} (k : Disjoint s t) : Disjoint (⋃ k ∈ s, S k) (⋃ k ∈ t, S k) :=
  disjoint_iUnion₂_left.2 fun _ a => disjoint_iUnion₂_right.2 fun _ b => d (k.forall_ne_finset a b)

theorem kills {P U : Fin m → ℕ → L.Sheaf Unit} {b} (u : ∀ k, Ambient (S k) (U k)) (p : ∀ k n, P k n ≤ U k n) (q : ∀ k n, Lies (S k) (P k n))
    (o : ∀ k n j, Sheaf.Apart (U k n) (I j)) (r : ∀ k, KillsAt v (b k) (P k) (fun n => U k n * I k) (U k)) :
    KillsAt v (φ b) (fun n => ∏ k ∈ s, P k n) (fun n => (∏ k ∈ s, U k n) * F) fun n => ∏ k ∈ s, U k n := by
  have w s n := (Ambient.prod u d s n).1
  have x (s : Finset _) n : Lies (⋃ k ∈ s, S k) (∏ k ∈ s, P k n) := Lies.prod fun k m => Lies.mono (q k n) (subset_iUnion₂ (s := fun k _ => S k) _ m)
  have y {s F φ} (h : Formula I s F φ) n := (Lies _).prod ((Lies _).prod (Lies.mul (w s n) (h.lies l)) (x s n)) (w s n)
  have z {s F φ} (h : Formula I s F φ) n : Sheaf.Apart (∏ k ∈ s, U k n) F :=
    .prod_left fun k _ => h.rec (fun _ => o ..) .top_right .bot_right (fun _ _ => .sup_right) (fun _ _ => .inf_right) fun _ _ _ => .mul_right
  have t (s : Finset _) : KillsAt v 0 (fun n => ∏ k ∈ s, P k n) (fun n => (∏ k ∈ s, U k n) * ⊤) fun n => ∏ k ∈ s, U k n := by
    simp only [Sheaf.mul_top]
    refine .self fun n => ?_
    induction s using Finset.cons_induction with
    | empty => rfl
    | cons k s m ih =>
      have e : Disjoint (S k) (⋃ k ∈ s, S k) := by simpa only [Finset.set_biUnion_singleton] using disjoint d (Finset.disjoint_singleton_left.2 m)
      simp only [Finset.prod_cons]
      exact ((Lies.apart (u k n).1 (x s n) e).mul_le_mul_left (p k n)).trans ((Lies.apart (u k n).1 (w s n) e).mul_le_mul_right ih)
  induction h with
  | @term s k j =>
    have c (P : Fin m → ℕ → L.Sheaf Unit) n := Finset.mul_prod_erase s (P · n) j
    have a n := Lies.apart (y (.term (Finset.mem_singleton_self k)) n) (y (s := s.erase k) .top n) (disjoint d (by simp))
    simp only [Finset.prod_singleton] at a
    simpa only [mul_mul_mul_comm _ (I k), c, add_zero, Sheaf.mul_top (I k)] using (r k).mul (t (s.erase k)) a
  | top => exact t _
  | bot => exact fun h => (h rfl).elim
  | sup h k a b =>
    exact min_rec' (KillsAt v · _ _ _) (a.mono le_rfl (fun _ => le_rfl) fun n => (z (h.sup k) n).mul_le_mul_right le_sup_left)
      (b.mono le_rfl (fun _ => le_rfl) fun n => (z (h.sup k) n).mul_le_mul_right le_sup_right)
  | inf h k a b => exact (a.sup_inf b).2.mono le_rfl (by simp) fun n => ((z h n).mul_inf (z k n)).ge
  | @mul _ _ F _ _ _ e h k a b =>
    simpa only [Finset.prod_union e, mul_mul_mul_comm _ F] using a.mul b fun n => Lies.apart (y h n) (y k n) (disjoint d e)

theorem grid_le (B : Finset ℝ≥0∞) (v : L.Place) (a) :
    (Measure.pi fun k => law (I k) v).real {e | ∃ b, (∀ k, b k ∈ B) ∧ e ≤ b ∧ φ b ≤ .ofReal a} ≤ 1 - tail F v a := by
  classical
  replace h : Formula I .univ F φ := by simpa using h.mul disjoint_compl_right .top
  let C (i : B) : Set ℝ≥0∞ := Iic i.1 ∩ ⋂ j < i, Ioi j.1
  let T : Set (Fin m → B) := {b | φ (fun k => (b k).1) ≤ .ofReal a}
  refine le_trans (b := ∑ b with b ∈ T, ∏ k, (law (I k) v).real (C (b k))) ?_ ?_
  · refine (measureReal_mono ?_ (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le {b | b ∈ T} fun b => univ.pi fun k => C (b k)).trans (by simp [Measure.real]))
    rintro e ⟨b, m, l, p⟩
    choose i x using fun k => exists_minimal_le_of_wellFoundedLT (fun i : B => e k ≤ i.1) ⟨b k, m k⟩ (l k)
    exact mem_biUnion (x := i) (Finset.mem_filter.2 ⟨by simp, (h.mono fun k _ => (x k).1).trans p⟩)
      fun k _ => ⟨(x k).2.1, mem_iInter₂.2 fun j l => not_le.1 ((x k).2.not_prop_of_lt l)⟩
  refine le_of_tendsto (x := 𝓝[<] (1 : ℝ)) (f := fun c => ∑ b with b ∈ T, ∏ k, c * (law (I k) v).real (C (b k)))
    (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))) ?_
  filter_upwards [Ioo_mem_nhdsLT one_pos] with c q
  obtain ⟨S, U, d, r⟩ := exists_chains l d B q v
  choose l u o P f r using r
  obtain ⟨Y, y, e⟩ := exists_grid (P := P) (p := fun k i => c * (law (I k) v).real (C i)) (T := T) u d (fun _ _ => mul_nonneg q.1.le (by simp))
    (fun k i s l => (f k i).mono le_rfl <| by
      rw [← Finset.mul_sum, ← measureReal_biUnion_finset (((pairwise_disjoint_on C).2 fun i j l => disjoint_left.2 fun _ a b =>
        (mem_Iic.1 a.1).not_gt (mem_Ioi.1 (mem_iInter₂.1 b.2 i l))).set_pairwise _) fun _ _ => measurableSet_Iic.inter (.iInter fun _ => .iInter fun _ => measurableSet_Ioi)]
      exact mul_le_mul_of_nonneg_left (measureReal_mono (iUnion₂_subset fun j m _ a => mem_Iic.2 ((mem_Iic.1 a.1).trans (Subtype.coe_le_coe.2 (l j m))))) q.1.le)
    fun _ _ l => (h.mono fun k _ => l k).trans
  refine le_sub_comm.1 (tail_le_of_fills (Ambient.prod u d .univ) (y.mono (by simp) (le_of_eq (by congr))) (fun n => .prod_left fun k _ =>
    h.rec (fun _ => o ..) .top_right .bot_right (fun _ _ => .sup_right) (fun _ _ => .inf_right) fun _ _ _ => .mul_right) (.mono ?_ le_rfl e fun _ => le_rfl))
  suffices ∀ t : Finset _, (∀ b ∈ t, b ∈ T) → KillsAt v (.ofReal a) (fun n => t.sup fun b => ∏ k, P k (b k) n) (fun n => (∏ k, U k n) * F)
    fun n => ∏ k, U k n from this _ (by simp)
  intro t m
  induction t using Finset.cons_induction with
  | empty => exact fun _ => ⟨0, (ord_zero v).le.trans (by simp), by simp, by simp, Null.zero.mono fun n =>
      div_nonpos_of_nonpos_of_nonneg (by simp [rest, cut_nonneg]) (by simp)⟩
  | cons b t _ ih =>
    rw [Finset.forall_mem_cons] at m
    exact ((h.kills l d u (fun k => (f k (b k)).le) (fun k => (f k _).lies) o fun k => r k _).sup_inf (ih m.2)).1.mono (max_le m.1 le_rfl)
      (fun _ => (Finset.sup_cons _).le) (by simp)

theorem tail_le (v : L.Place) (a) : tail F v a ≤ ((Measure.pi fun k => law (I k) v).map φ).real (Ioi (.ofReal a)) := by
  refine le_of_forall_lt fun t k => ?_
  obtain ⟨b, q, k⟩ := exists_lt_tail ((tail_max F v a).symm ▸ k)
  rw [map_measureReal_apply h.continuous.measurable measurableSet_Ioi, ← compl_compl (φ ⁻¹' _),
    probReal_compl_eq_one_sub (h.continuous.measurable measurableSet_Ioi).compl]
  refine k.trans_le (le_sub_comm.1 (ENNReal.toReal_le_of_le_ofReal (by simp) ?_))
  obtain ⟨D, c, x, -, y⟩ := exists_countable_dense_bot_top ℝ≥0∞
  have := c.to_subtype
  let E (B : Finset D) := {e | ∃ r, (∀ k, r k ∈ B.image (·.1)) ∧ e ≤ r ∧ φ r ≤ .ofReal b}
  have w : Monotone E := fun _ _ l _ => Exists.imp fun _ => And.imp_left fun m k => Finset.image_subset_image l (m k)
  refine le_trans ?_ (w.measure_iUnion.trans_le (iSup_le fun B =>
    (ENNReal.le_ofReal_iff_toReal_le (by simp) (by simp)).2 (h.grid_le l d _ v b)))
  apply measure_mono
  intro e p
  change ¬ENNReal.ofReal a < φ e at p
  have z : e ∈ closure (univ.pi fun k => Ici (e k) ∩ D) := mem_closure_pi.2 fun k _ => (eq_top_or_lt_top (e k)).elim
    (fun h => subset_closure ⟨self_mem_Ici, y _ (h ▸ isTop_top)⟩) fun h => closure_mono (inter_subset_inter_left _ Ioi_subset_Ici_self)
      (closure_minimal (x.open_subset_closure_inter isOpen_Ioi) isClosed_closure ((closure_Ioi' ⟨_, h⟩).ge self_mem_Ici))
  obtain ⟨r, o, z⟩ := mem_closure_iff.1 z _ (isOpen_lt h.continuous (continuous_const (y := .ofReal b)))
    ((not_lt.1 p).trans_lt (ENNReal.ofReal_lt_ofReal_iff'.2 (max_lt_iff.1 q)))
  exact mem_iUnion_of_mem (Finset.univ.image fun k => ⟨r k, (z k trivial).2⟩) ⟨r, fun k => Finset.mem_image_of_mem Subtype.val
    (Finset.mem_image_of_mem (fun k => (⟨r k, _⟩ : D)) (Finset.mem_univ k)), fun k => (z k trivial).1, le_of_lt o⟩

theorem law_eq (v : L.Place) : law F v = (Measure.pi fun k => law (I k) v).map φ := by
  let μ := Measure.pi fun k => law (I k) v
  have two {s F G φ ψ} (h : Formula I s F φ) (k : Formula I s G ψ) (a : law F v = μ.map φ) (b : law G v = μ.map ψ) :=
    have i {F φ} (h : Formula I s F φ) : IsProbabilityMeasure (μ.map φ) := ⟨by simp [Measure.map_apply h.continuous.measurable]⟩
    have := i (h.sup k)
    have := i (h.inf k)
    eq_of_tail_le (fun x => (h.sup k).tail_le l d v x) (fun x => (h.inf k).tail_le l d v x) fun x => by
      simp only [tail, a, b, map_measureReal_apply, h.continuous.measurable, k.continuous.measurable, (h.sup k).continuous.measurable,
        (h.inf k).continuous.measurable, measurableSet_Ioi]
      rw [← measureReal_union_add_inter (μ := μ) (s := φ ⁻¹' _) (k.continuous.measurable measurableSet_Ioi), add_comm]
      congr 2 <;> ext <;> simp
  induction h with
  | term => exact (measurePreserving_eval (fun k => law (I k) v) _).map_eq.symm
  | top => simpa using law_sheaf (X := (⊤ : L.Sub Unit)) (by simp) v
  | bot => simpa using law_sheaf (X := (⊥ : L.Sub Unit)) (by simp) v
  | sup h k a b => exact (two h k a b).1
  | inf h k a b => exact (two h k a b).2
  | mul e h k a b =>
    rw [law_mul (Lies.apart (h.lies l) (k.lies l) (disjoint d e)), a, b]
    refine (IndepFun.map_add_eq_map_conv_map h.continuous.measurable k.continuous.measurable ?_).symm
    obtain ⟨⟨f, x, rfl⟩, g, y, rfl⟩ := h.factors, k.factors
    exact ((iIndepFun_pi (μ := fun k => law (I k) v) fun _ => aemeasurable_id).indepFun_finset _ _ e measurable_pi_apply).comp x y

end Formula

theorem atLeast_eq_sorted {I : ℕ → L.Sheaf Unit} (h : Separate I m) (k) : atLeast (.range m) I k = sorted I m k := by
  let X i : ((Fin m → ℝ≥0∞) → ℝ≥0∞)ᵒᵈ := OrderDual.toDual fun e => if l : i < m then e ⟨i, l⟩ else 0
  let R F (φ : ((Fin m → ℝ≥0∞) → ℝ≥0∞)ᵒᵈ) := Formula (fun i : Fin m => I i) .univ F (OrderDual.ofDual φ)
  have x i (l : i < m) : R (I i) (X i) := by simpa [R, X, l] using Formula.term (I := fun i : Fin m => I i) (Finset.mem_univ ⟨i, l⟩)
  have a := sorted_rel R .top .bot .sup .inf x k
  have b : R (atLeast (.range m) I k) (atLeast (.range m) X k) := by
    simp only [atLeast]
    have y (t : Finset ℕ) (l : t ⊆ .range m) : R (t.inf I) (t.inf X) := by
      induction t using Finset.cons_induction with
      | empty => exact .top
      | cons i t _ ih => rw [Finset.cons_subset] at l; simp only [Finset.inf_cons]; exact (x i (Finset.mem_range.1 l.1)).inf (ih l.2)
    refine Finset.induction_on' ((Finset.range m).powersetCard k) .bot fun t _ l _ _ ih => ?_
    simp only [Finset.sup_insert]; exact (y t (Finset.mem_powersetCard.1 l).1).sup ih
  have e n k : atLeast (.range n) X k = sorted X n k := by
    induction n generalizing k with
    | zero => cases k <;> simp
    | succ n ih => cases k; simp; rw [Finset.range_add_one, atLeast_insert (by simp), ← Finset.sup_inf_distrib_right, ← atLeast, ih, ih, sorted_succ]
  have w : words I m k ≤ atLeast (.range m) I k := (words_eq_sup h k).trans_le (Finset.sup_mono_fun fun _ _ => prod_le_inf ..)
  have u := atLeast_le_sorted I m k
  have s := (sat.mono u).antisymm ((sat_words h k).ge.trans (sat.mono w))
  have t := (hiddenLength_anti w (s.trans (sat_words h k).symm).le).trans_eq (hiddenLength_words h k)
  obtain ⟨S, l, d⟩ := h
  have d : Pairwise fun i j : Fin m => Disjoint (S i) (S j) := (pairwise_disjoint_on _).2 fun i j => d j j.2 i
  have y v := (Formula.law_eq (e m k ▸ b) (fun i => l i i.2) d v).trans (Formula.law_eq a (fun i => l i i.2) d v).symm
  exact eq_of_le u s.ge (by simpa only [hid, locLen, tail, sheafCorank, s, y, sub_le_sub_iff_right] using t)

end GaussianFoundations.Places.Proof
end
end

-- Places/Main.lean
section
noncomputable section
namespace GaussianFoundations.Places.Proof
open Lin.Sub Sheaf MeasureTheory Set Filter Topology
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] {ι : Type} [Finite ι] {V V' : L.Div}

theorem isLat_ideal (V : L.Div) : IsLat (ideal V) ⊤ := ⟨le_top, by simp, by simp⟩

def divLat (V : L.Div) : Lim (Lat L) := .of (lat (ideal V) ⊤)

theorem below_div (h : V ≤ V') : Below (divLat V) (divLat V') := by
  simp [Below, divLat, ← Lim.of_sub, (isLat_ideal V).col_sub (isLat_ideal V') (by simp), len_of_le (ideal_anti h)]

def divisorIdeal (V : L.Div) : IdealMonoid₂ (Lim (Lat L)) := .mk (below_div (le_refl V))

theorem col_divLat (h : 0 ≤ V) : (lat (ideal V) ⊤).col = ddeg V := by simp [(isLat_ideal V).col, height_ideal h]
theorem integral_div (h : 0 ≤ V) : ∫ v, depth (divisorIdeal V) v = ddeg V := (integral_depth _).trans ((IdealMonoid₂.col_congr (IdealMonoid₂.rep_mk _)).trans (col_divLat h))

theorem depth_div_add (h : 0 ≤ V) (k : 0 ≤ V') : ∀ᵐ v, depth (divisorIdeal (V + V')) v = depth (divisorIdeal V) v + depth (divisorIdeal V') v := by
  convert ae_depth_add (divisorIdeal V) (divisorIdeal V')
  simp [divisorIdeal, ← IdealMonoid₂.mk_add, divLat, ← Lim.of_add, lat_add (isLat_ideal V) (isLat_ideal V') (by simp), ideal_add h k]

theorem depth_div_inf (h : 0 ≤ V) (k : 0 ≤ V') : ∀ᵐ v, depth (divisorIdeal (V ⊓ V')) v = min (depth (divisorIdeal V) v) (depth (divisorIdeal V') v) := by
  have : divisorIdeal (V ⊓ V') = divisorIdeal V ⊓ divisorIdeal V' := by
    simp [divisorIdeal, ← IdealMonoid₂.mk_inf, divLat, ← Lim.of_inf, lat_inf (isLat_ideal V) (isLat_ideal V') (by simp), ideal_inf h k]
  filter_upwards [ae_ord_ne_top (divisorIdeal V), ae_ord_ne_top (divisorIdeal V')] with v a b using by simp [this, depth, ENNReal.toReal_min a b]

theorem depth_div_smul {c : ℝ} (h : 0 ≤ V) (p : 0 ≤ c) : ∀ᵐ v, depth (divisorIdeal (c • V)) v = c * depth (divisorIdeal V) v := by
  have e {V : L.Div} (h : 0 ≤ V) (n : ℕ) : ∀ᵐ v, depth (divisorIdeal ((n : ℝ) • V)) v = n * depth (divisorIdeal V) v := by
    induction n with
    | zero => simpa using depth_div_add (le_refl (0 : L.Div)) le_rfl
    | succ n ih => filter_upwards [ih, depth_div_add (smul_div_nonneg n.cast_nonneg h) h] with v a b using by simp [add_smul, a, b, add_mul]
  have k := smul_div_nonneg p h
  have l (n : ℕ) : ∀ᵐ v, ⌊c * n⌋₊ * depth (divisorIdeal V) v ≤ n * depth (divisorIdeal (c • V)) v := by
    filter_upwards [e h ⌊c * n⌋₊, e k n, ae_ord_ne_top (divisorIdeal ((n : ℝ) • c • V))] with v a b f
    rw [← a, ← b]; refine ENNReal.toReal_mono f (ord_mono (((IdealMonoid₂.rep_mk _).1.trans (below_div ?_)).trans (IdealMonoid₂.rep_mk _).2) v)
    rw [smul_smul, mul_comm _ c]; exact fun i => mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (h i)
  refine EventuallyEq.symm ((integral_eq_iff_of_ae_le ((integrable_depth _).const_mul c) (integrable_depth _) ((ae_all_iff.2 l).mono fun v l => ?_)).1
    (by simp [integral_const_mul, integral_div, h, k]))
  refine le_of_tendsto' (((tendsto_nat_floor_mul_div_atTop p).comp tendsto_natCast_atTop_atTop).mul_const _) fun n => ?_
  exact (div_mul_eq_mul_div ..).trans_le (div_le_of_le_mul₀ n.cast_nonneg (by simp) ((l n).trans_eq (mul_comm ..)))

theorem ae_rand_ideal {Λ : Type} [Limits Λ] {z : Λ} (h : Below z z) : ∀ᵐ v, rand z v = .dirac (ord (.mk h) v) := by
  have e := ofReal_col_inf_ideal z h
  have l := lintegral_tails_le z
  simp only [tails, lintegral_real_Ioi] at l
  rw [h.col_inf] at e
  filter_upwards [ae_eq_of_ae_le_of_lintegral_le (.of_forall fun v => lintegral_mono fun _ => min_le_left ..) (e.symm.trans_ne (by simp))
      ((random (p := True) z).lintegral measurable_id' measurable_snd).aemeasurable (l.trans_eq e),
    ae_eq_of_ae_le_of_lintegral_le (.of_forall fun v => (lintegral_mono fun _ => min_le_right ..).trans_eq (by simp)) (e.symm.trans_ne (by simp))
      (measurable_ord _).aemeasurable ((ofReal_col h).ge.trans_eq e), ae_ord_ne_top (.mk h)] with v a b f
  have x := ae_eq_of_ae_le_of_lintegral_le (.of_forall fun _ => min_le_left ..) (b.trans_ne f) aemeasurable_id a.ge
  have y := ae_eq_of_ae_le_of_lintegral_le (.of_forall fun _ => min_le_right ..) (b.trans_ne f) aemeasurable_const (by simp [b])
  simpa using Measure.map_congr (x.symm.trans y)

theorem lenMod_div (h : 0 ≤ V) (F : L.Sheaf ι) : lenMod (depth (divisorIdeal V)) F = len F ((ideal V).pow ι) := by
  obtain ⟨Ψ, d, t⟩ := dens_tail F
  have e := cut_top_eq (F := F) (isLat_ideal V) (by simp) (by simp)
  have k : cut F ⊤ (lat (ideal V) ⊤) = ∫ v, prim (tail F) v (depth (divisorIdeal V) v) :=
    (tendsto_const_nhds_iff.1 (t (divLat V))).trans (d.eq (below_div le_rfl))
  rw [k, col_divLat h, ← integral_div h, ← integral_const_mul,
    ← integral_sub ((integrable_depth _).const_mul _) (d.integrable (integrable_depth _))] at e
  simp at e
  exact (integral_congr_ae (.of_forall fun v => lenTo_eq F v (depth_nonneg ..))).trans e.symm

theorem exists_share (x : Lat L) : ∃ s, Continuous s ∧ ∀ᵐ v, tails (rand (Lim.of x)) v 0 = s v := by
  obtain ⟨g, c, e⟩ := (idealSpectrum _).exists_continuous (((random (p := True) (Lim.of x)).measurable_tails.comp (measurable_prodMk_right (y := 0))).ennreal_ofReal)
  exact ⟨_, (ENNReal.continuous_truncateToReal ENNReal.one_ne_top).comp c, e.mono fun v h => by
    simp [← h, ENNReal.truncateToReal, tails, prob_le_one]; rfl⟩

def part (x : Lat L) : Spot (Lim (Lat L)) → ℝ := (exists_share x).choose

theorem part_spec (x : Lat L) : Continuous (part x) ∧ ∀ᵐ v, tails (rand (Lim.of x)) v 0 = part x v := (exists_share x).choose_spec

theorem eventually_thin {Λ : Type} [Lattices Λ] {N : Lim Λ} {x : Λ} {s ε : ℝ} (q : 0 < ε) (b : Below N N) (p : 0 < col N)
    (h : ∀ z, Below z N → |col (Lim.of x ⊓ z) - s * col z| ≤ ε * col z) :
    ∀ᶠ n in hyperfilter ℕ, ∀ y, (∀ w, col (y - w) ≤ col (N.seq n - w)) → |col (x ⊓ y) - s * col y| ≤ 2 * ε * col (N.seq n) := by
  by_contra k
  have i n : Nonempty {y // ∀ w, col (y - w) ≤ col (N.seq n - w)} := ⟨⟨_, fun _ => le_rfl⟩⟩
  obtain ⟨y, k⟩ := (skolem (α := fun n => {y // ∀ w, col (y - w) ≤ col (N.seq n - w)})
    (P := fun n y => 2 * ε * col (N.seq n) < |col (x ⊓ y.1) - s * col y.1|)).1 ((Ultrafilter.eventually_not.2 k).mono fun _ h => by simpa using h)
  let z := N.ofLe (fun n => (y n).1) fun n => by simpa [col_sub] using (y n).2 0
  have l : Below z N := le_trans (le_of_tendsto_of_tendsto' (z - N).tendsto (N - N).tendsto fun n => (y n).2 _) b
  have := le_of_tendsto_of_tendsto (N.tendsto.const_mul (2 * ε)) ((Lim.of x ⊓ z).tendsto.sub (z.tendsto.const_mul s)).abs (k.mono fun _ h => h.le)
  nlinarith [h z l, l.col_le]

theorem exists_fibre (v : Spot (Lim (Lat L))) : ∃ Φ : Fibre L, ∀ {ι : Type} [Finite ι] (F : L.Sheaf ι),
    letI := Φ.tensor; rk (Φ.image F) = rk (sat F) * (1 - part (tor F) v) := by
  have (T : Finset (Lat L × Ioi (0 : ℝ))) : ∃ N : Lat L, 0 < col N ∧ ∀ a ∈ T, ∀ y, (∀ w, col (y - w) ≤ col (N - w)) →
      |col (a.1 ⊓ y) - part a.1 v * col y| ≤ 2 * a.2.1 * col N := by
    obtain ⟨N, p, h⟩ := exists_thin v (fun a : Lat L × Ioi (0 : ℝ) => Lim.of a.1) (s := fun a => part a.1) (ε := (·.2.1))
      (fun a => (part_spec a.1).1) (fun a => (part_spec a.1).2)
      (fun a => a.2.2) T
    obtain ⟨n, k⟩ := ((N.rep.tendsto.eventually_const_lt p).and (T.eventually_all.2 fun a k => eventually_thin a.2.2 N.below p (h a k))).exists
    exact ⟨_, k⟩
  choose N p h using this
  choose Y X e l _ using fun T => (N T).exists_rep (⊤ : L.Sheaf Unit)
  simp only [← e] at p h
  refine Thin.exists_fibre ⟨fun F => rk (sat F) * (1 - part (tor F) v), _, atTop, inferInstance, Y, X,
    fun T => (l T).le.lt_of_ne fun e => (p T).ne' (by rw [col_eq, (l T).col, e]; simp), fun T => (l T).sat_eq.ge, fun F ε q => ?_⟩
  obtain ⟨δ, q, k⟩ := exists_pos_mul_lt q (2 * rk (sat F))
  filter_upwards [eventually_ge_atTop {(tor F, ⟨δ, q⟩)}] with T m g X' Y' a b c x y
  have u := (l T).upper (a.trans b) c
  have w := ((l T).upper a (b.trans c)).lower b c
  have r {Y X : L.Sheaf Unit} (h : IsLat Y X) : len X Y = rk (sat X) * (lat Y X).col := by rw [h.col, len_of_ge h.le, mul_div_cancel₀ _ h.pos.ne']
  have t : cut (move g F) ⊤ (lat Y' X') = cut F ⊤ (lat Y' X') := by simpa using cut_move (lat Y' X') g F ⊤
  rw [cut_top_eq w y x, t, cut_top, cut_tor, r w, r (l T), u.sat_eq, mul_left_comm, mul_left_comm ε, ← mul_sub, abs_mul, abs_of_pos u.pos]
  refine mul_le_mul_of_nonneg_left ?_ u.pos.le
  have h := abs_le.1 (h T _ (Finset.singleton_subset_iff.1 m) _ ((l T).col_sub_le w a c))
  have p := p T
  simp only [col_eq] at h p
  rw [sheafCorank, abs_le]; constructor <;> nlinarith [rk_nonneg (sat F), h.1, h.2]

instance (priority := 50) GaussianFoundations.Places.instPlaces : Places L where
  law_product h v := (product_laws h v).1
  tail_left_sup_right h v := (product_laws h v).2
  tail_sup_inf i a b l := (sup_inf_laws (Lies.apart_compl i a) (Lies.apart_compl i b) l).1
  tail_sorted h := tail_sorted h
  law_words := law_words
  hiddenLength_sup_pow h := (pow_laws h).2.2.2
  hiddenLength_sorted_le h _ _ a b k := (hiddenLength_sorted_le h a b k).2
  hiddenLength_words := hiddenLength_words
  order V := depth (divisorIdeal V)
  order_nonneg _ := depth_nonneg _
  measurable_order _ := measurable_depth _
  integrable_order _ := integrable_depth _
  integral_order := integral_div
  order_add := depth_div_add
  order_inf := depth_div_inf
  order_smul := depth_div_smul
  law_ideal {V} _ := by
    filter_upwards [ae_rand_ideal (below_div (le_refl V)), ae_ord_ne_top (divisorIdeal V)] with v h f
    rw [law_eq_smul_dirac_add_smul_rand, depth, ENNReal.ofReal_toReal f]; exact Eq.trans (by simp [sheafCorank, own, divLat]) h
  lenMod_order := lenMod_div
  fibre v := (exists_fibre v).choose
  continuous_rk_image F := (continuous_const.mul (continuous_const.sub (part_spec (tor F)).1)).congr
    fun v => ((exists_fibre v).choose_spec F).symm
  ae_rk_image F := (part_spec (tor F)).2.mono fun v h => ((exists_fibre v).choose_spec F).trans (by rw [tail_eq, h, sheafCorank]; ring)
  tail_inf_comap f _ _ b h := by simpa only [ENNReal.ofReal_zero, tsub_pos_iff_lt] using tail_inf_comap f b h le_rfl

end GaussianFoundations.Places.Proof
end
end

-- CodesAndCurves/Main.lean
section
noncomputable section
namespace GaussianFoundations
open Filter Probe RiemannRochFamily
variable {Z : Flow} {b : Bounds Z} {F G : Family Z}

namespace Probe

theorem Rich.linear {P} (h : Rich b P F.A) (low : ∃ a > 0, ∀ z X, Bdl X → dist X (F.A z) < a → a * Z.exp z ≤ ht X) : F.Linear := by
  have r z := (h.rk_eq z).trans (h.rk_eq 1).symm
  have r1 : rk (F.A 1) < 1 := not_le.1 fun l => by
    obtain ⟨a, p, H⟩ := low
    exact p.not_ge (by simpa using H 1 ⊤ Bdl.top (by rwa [eq_of_le_of_rk_le (a := F.A 1) le_top (by simpa), dist_self]))
  refine ⟨h.bdl, r, h.uniformContinuous, ⟨_, h.ht_le⟩, low, b.sites, b.countable, h.on, fun δ d => ?_⟩
  obtain ⟨C, -, H⟩ := h.congruences.exists_neutral h.on h.bdl h.ht_le r r1 d
  exact ⟨C, fun s g z ξ R hg hξ hR hz => (H s g z ξ R hg hξ hR hz).imp fun _ h => ⟨h.1, h.2.2⟩⟩

theorem Rich.derived (h : Rich b Neutral F.A) (d : F.Derived G) : Rich b Neutral G.A := by
  induction d with
  | refl => exact h
  | limit G H ξ Λ _ t ih => exact (Rich.limit Λ ih (fun _ => rfl) t).neutral
  | extension G H φ _ _ e ih => exact funext e ▸ (ih.map φ (Q := ⊤) fun _ _ => trivial).neutral

theorem Rich.solution (h : Rich b Neutral F.A) (G : F.Solution) : Rich b G.Λ.constants.toClass G.A :=
  Rich.limit G.Λ (fun n => h.derived (G.derived_term n)) (fun _ => rfl) G.to_A

end Probe

theorem PrimeDivisors.InheritsDistanceBounds.derived {L : Lin} [World L] {P} {D : PrimeDivisors L P} {A} (h : D.InheritsDistanceBounds A F.A) (d : F.Derived G) : D.InheritsDistanceBounds A G.A := by
  induction d with
  | refl => exact h
  | limit G H ξ Λ _ t ih => exact .limit Λ ih (fun _ => rfl) t
  | extension G H φ _ _ e ih => exact funext e ▸ ih.map φ

instance codesGiveCurves [RiemannRoch] : CodesGiveCurves := by
  refine ⟨fun {Z π L} _ c inj => ?_⟩
  obtain ⟨b, f, lip, ⟨W⟩⟩ := c.exists_windows
  obtain ⟨L₁, _, ⟨Λ⟩⟩ := HasLimits.out (hyperfilter ℕ) (fun _ => L) (fun _ => 1) Nat.hyperfilter_le_atTop fun _ => one_pos
  obtain ⟨A, t, f₁⟩ := b.exists_limit Λ (A := fun _ => c.A) (C := fun _ => b.height) (by simpa) tendsto_const_nhds
  let F : Family Z := ⟨L₁, A⟩
  have rich : Rich b Neutral F.A := W.rich f Λ t
  have heir : c.InheritsDistanceBounds c.A F.A := .limit Λ (ξ := 0) (fun _ => .self) (by simp) (by simpa)
  obtain ⟨G⟩ := RiemannRoch.out F <| rich.linear <| have ⟨c₁, e, _⟩ := heir.exists_code f f₁; e ▸ c₁.le_ht
  have rich := rich.solution G
  obtain ⟨c', e, lip', -⟩ := (heir.derived G.derived).exists_code f rich.1
  obtain ⟨X, -, eX, l⟩ := rich.exists_curve (f.injective rich.1 inj) G.sections.some fun u n g z K h =>
    e ▸ c'.rk_translate g z (G.Λ.constants.neutral h) u
  exact ⟨G.L, _, _, _, c', X, eX.trans e.symm, fun h => ⟨lip' h, l (lip h)⟩⟩

end GaussianFoundations
end
end

-- CodesAndCurves/CodesAnyClasses.lean
section
noncomputable section
namespace GaussianFoundations
open Filter Topology Probe RiemannRochFamily
variable {Z : Flow} {L L' : Lin} [World L] [World L']

def Primes.toAny (π : Primes Z) : AnyPrimes Z := ⟨π.P, π.cls, π.pos_pos, (π.exists_window one_pos).imp fun _ h =>
  ⟨h.1, (tendsto_real.eventually h.2).frequently.mono fun t ⟨s, near, l⟩ => ⟨s, fun p m => by simpa using (Z.abs_pos_sub_le ..).trans (near p m), l⟩⟩⟩

def Code.toAny {π : Primes Z} (c : Code L π) : AnyCode L π.toAny := { c with rk_eq := (c.rk_eq · 1), le_ht := c.le_ht }

variable {π : AnyPrimes Z}

theorem AnyPrimes.exists_cell (π : AnyPrimes Z) {δ : ℝ} (d : 0 < δ) : ∃ c > 0, ∀ T, ∃ (u : Z) (s : Finset π.P), T ≤ Z.pos u ∧
    (∀ p ∈ s, T < Z.pos (π.cls p) ∧ dist (π.cls p) u < δ) ∧ c ≤ ∑ p ∈ s, Z.pos (π.cls p) / Z.exp (π.cls p) := by
  classical
  obtain ⟨c, c0, h⟩ := π.mertens
  obtain ⟨q, N, cell⟩ := exists_cells (Z.isCompact_setOf_pos_mem_Icc (-1) 1) d
  have ne : N.Nonempty := ⟨_, (cell 1 (by simp)).1⟩
  refine ⟨c / N.card, by positivity, fun T => ?_⟩
  obtain ⟨t, ⟨s, near, l⟩, far⟩ := (h.and_eventually (eventually_gt_atTop (T + 1))).exists
  have cell p (m : p ∈ s) := cell (π.cls p / Z.real t) (by simpa using abs_le.1 (near p m))
  obtain ⟨u, -, l⟩ := Finset.exists_le_sum_fiber_of_maps_to_of_nsmul_le_sum (fun p m => (cell p m).1) ne (b := c / N.card)
    (le_trans (by rw [nsmul_eq_mul, mul_div_cancel₀ _ (by positivity)]) l)
  obtain ⟨p, m⟩ := Finset.nonempty_of_sum_ne_zero (lt_of_lt_of_le (by positivity) l).ne'
  obtain ⟨m, e⟩ := Finset.mem_filter.1 m
  refine ⟨u * Z.real t, _, by rw [Z.pos_mul, Z.pos_real, ← e]; linarith [(cell p m).2.1.1], fun p m => ?_, l⟩
  obtain ⟨m, e⟩ := Finset.mem_filter.1 m
  exact ⟨by linarith [(abs_le.1 (near p m)).1], by simpa [← dist_div_right (π.cls p) _ (Z.real t), e] using (cell p m).2.2⟩

namespace AnyCode
variable (c : AnyCode L π)

theorem exists_divisors {ε : ℝ} (e : 0 < ε) : ∃ a > 0, ∃ (V : ℕ → L.Div) (u : ℕ → Z), Pairwise (fun m n => V m ⊓ V n = 0) ∧
    ∀ n, 0 ≤ V n ∧ ddeg (V n) = a ∧ n ≤ Z.pos (u n) ∧ ∀ z, distAt (Z.exp z • V n) (c.A z) (c.A (z / u n)) ≤ ε := by
  obtain ⟨δ, d, close⟩ := Metric.uniformContinuous_iff.1 c.uniformContinuous _ (half_pos e)
  obtain ⟨h, h0, con⟩ := c.congruent _ (half_pos e)
  obtain ⟨a, a0, H⟩ := π.exists_cell d
  choose u s far near heavy using H
  obtain ⟨T₀, bad⟩ := ((eventually_cofinite.1 con).image fun p => Z.pos (π.cls p)).bddAbove
  obtain ⟨T, T0, apart⟩ := exists_seq_of_forall_finset_exists (fun T : ℕ => T₀ ≤ T) (fun T T' => T < T' ∧ ∀ p ∈ s T, Z.pos (π.cls p) ≤ T') fun t _ =>
    have far := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
    ((far T₀).and (t.eventually_all.2 fun T _ => (eventually_gt_atTop T).and ((s T).eventually_all.2 fun p _ => far _))).exists
  let w p := Z.pos (π.cls p) / Z.exp (π.cls p)
  have w0 p : 0 < w p := div_pos (π.pos_pos p) (Z.exp_pos _)
  have : ∀ T, ∃ k > 0, k ≤ h ∧ k * ∑ p ∈ s T, w p = h * a := fun T =>
    have p := a0.trans_le (heavy T)
    ⟨h * a / _, by positivity, (div_le_iff₀ p).2 (by grw [← heavy T]), div_mul_cancel₀ _ p.ne'⟩
  choose k k0 kh total using this
  have pos T p := mul_pos (k0 T) (w0 p)
  have pos' T p := smul_nonneg (pos T p).le (c.div_nonneg p)
  have deg T : ddeg (∑ p ∈ s T, (k T * w p) • c.div p) = h * a := by simpa [c.divisorDegree_div, Finset.mul_sum] using total T
  refine ⟨h * a, by positivity, fun n => ∑ p ∈ s (T n), (k (T n) * w p) • c.div p, fun n => u (T n), fun m n ne => ?_,
    fun n => ⟨Finset.sum_nonneg fun p _ => pos' _ p, deg _, le_trans (mod_cast StrictMono.le_apply fun m n l => (apart m n l).1) (far _), fun z => ?_⟩⟩
  · refine sum_inf_sum (pos' _) (pos' _) fun p hp q hq => smul_inf_smul (pos ..).le (pos ..).le (c.div_inf ?_)
    rintro rfl
    rcases ne.lt_or_gt with l | l
    exacts [((apart _ _ l).2 p hp).not_gt (near _ p hq).1, ((apart _ _ l).2 p hq).not_gt (near _ p hp).1]
  have z0 := Z.exp_pos z
  refine le_of_mul_le_mul_left (a := ddeg (Z.exp z • ∑ p ∈ s (T n), (k (T n) * w p) • c.div p)) ?_ (by rw [map_smul, deg]; positivity)
  rw [Finset.smul_sum, mul_distAt_sum _ _ (fun p _ => smul_nonneg z0.le (pos' _ p))
    fun p _ q _ ne => smul_inf_smul z0.le z0.le (smul_inf_smul (pos ..).le (pos ..).le (c.div_inf ne)), map_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun p m => (lenDist_le_add (smul_nonneg z0.le (pos' _ p)) _ (c.A (z / π.cls p)) _).trans ?_
  rw [lenDist, ← mul_add, ← add_halves ε]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ (close (by simpa using (near _ p m).2)).le) (divisor_degree_nonneg (smul_nonneg z0.le (pos' _ p)))
  have con := not_not.1 (fun no => (bad ⟨p, no, rfl⟩).not_gt ((T0 n).trans_lt (near _ p m).1)) (z / π.cls p)
  rw [div_mul_cancel] at con
  rw [smul_smul]
  refine (distAt_smul_mono _ _ (c.div_nonneg p) (mul_pos z0 (pos ..)) ?_).trans con
  have := w0 p
  grw [kh]; exact le_of_eq (by simp [w, div_eq_mul_inv]; ring)

end AnyCode

structure Probe.Like (A₀ : Z → L.Sub Unit) (C a : ℝ) (A : Z → L'.Sub Unit) : Prop where
  ht_le (z) : Bdl (A z) ∧ ht (A z) ≤ C * Z.exp z
  rk_eq (z) : rk (A z) = rk (A₀ 1)
  dist_le {z z' ε} : (∀ u, dist (A₀ (z * u)) (A₀ (z' * u)) ≤ ε) → dist (A z) (A z') ≤ ε
  le_ht (z X) : Bdl X → (a - dist X (A z)) * Z.exp z ≤ ht X

namespace Probe.Like
variable {A₀ : Z → L.Sub Unit} {A : Z → L'.Sub Unit} {C a : ℝ} {F G : Family Z}

theorem derived (h : Like A₀ C a F.A) (d : F.Derived G) : Like A₀ C a G.A := by
  induction d with
  | refl => exact h
  | limit G H ξ Λ _ t ih =>
    refine ⟨fun z => (t z).ht_le (.of_forall fun n => ((ih n).ht_le _).imp_right fun l => ?_),
      fun z => tendsto_nhds_unique (t z).tendsto_rk (by simp [(ih _).rk_eq]),
      fun l => le_of_tendsto' ((t _).tendsto_dist (t _)) fun n => (ih n).dist_le (by simp [mul_assoc, l]), fun z Y b => ?_⟩
    · simpa [div_le_iff₀ (Λ.pos n), mul_assoc] using l
    obtain ⟨X, x⟩ := Λ.exists_best b
    exact le_of_tendsto_of_tendsto' (((x.lim.tendsto_dist (t z)).const_sub a).mul_const _) x.tendsto_ht fun n => by
      simpa [le_div_iff₀ (Λ.pos n), mul_assoc] using (ih n).le_ht (z * Z.real (ξ n)) _ (x.bdl n)
  | extension G H φ _ k e ih =>
    rw [← funext e]
    refine ⟨fun z => by simpa only [φ.bdl_iff, φ.ht_eq (ih.ht_le z).1] using ih.ht_le z, by simpa using ih.rk_eq, fun l => by simpa using ih.dist_le l,
      fun z X b => ?_⟩
    have bound {K : Lin} [World K] (Y : K.Sub Unit) : Limit.Bound (fun _ => 0) 0 (Z.exp z) Y Y (-a * Z.exp z) ↔
        ∀ X, Bdl X → (a - dist X Y) * Z.exp z ≤ ht X := forall₂_congr fun X _ => by
      rw [deg, Degrees.vol_zero, ← dist_eq_excess_add_excess]; constructor <;> intro <;> linarith
    exact (bound _).1 (by simpa only [map_zero] using k.keeps (Z.exp_pos z).le ((bound _).2 (ih.le_ht z))) X b

theorem uniformContinuous (h : Like A₀ C a A) (u : UniformContinuous A₀) : UniformContinuous A :=
  Metric.uniformContinuous_iff.2 fun ε e => (Metric.uniformContinuous_iff.1 u _ (half_pos e)).imp fun δ d =>
    ⟨d.1, fun z z' l => (h.dist_le fun u => (d.2 (by simpa)).le).trans_lt (half_lt_self e)⟩

theorem exists_le_ht (h : Like A₀ C a A) (p : 0 < a) : ∃ a > 0, ∀ z X, Bdl X → dist X (A z) < a → a * Z.exp z ≤ ht X :=
  ⟨a / 2, half_pos p, fun z X b l => le_trans (mul_le_mul_of_nonneg_right (by linarith) (Z.exp_pos z).le) (h.le_ht z X b)⟩

end Probe.Like

theorem RiemannRochFamily.Family.Derived.copies {𝒰 : Ultrafilter ℕ} (Λ : ModelUltralimit 𝒰 (fun _ => L) (fun _ => 1) L') {A : Z → L.Sub Unit} {A'}
    (t : ∀ z, Λ.To (fun _ => A z) (A' z)) : Family.Derived ⟨L, A⟩ ⟨L', A'⟩ := by
  revert Λ
  rw [← Real.exp_zero]
  exact fun Λ t => .limit (fun _ => ⟨L, A⟩) _ 0 Λ (fun _ => .refl) (by simpa)

namespace AnyCode
variable (c : AnyCode L π)

theorem exists_like : ∃ C, ∃ a > 0, Like c.A C a c.A := by
  obtain ⟨C, hC⟩ := c.ht_le
  obtain ⟨a, a0, ha⟩ := c.le_ht
  refine ⟨C, a, a0, fun z => ⟨c.bdl z, hC z⟩, c.rk_eq, fun h => by simpa using h 1, fun z X b => ?_⟩
  have := Z.exp_pos z
  rcases lt_or_ge (dist X (c.A z)) a with l | l
  · nlinarith [ha z X b l, dist_nonneg (x := X) (y := c.A z)]
  · nlinarith [ht_nonneg b]

theorem derived {G : Family Z} (d : Family.Derived ⟨L, c.A⟩ G) : ∃ c' : AnyCode G.L π, c'.A = G.A := by
  obtain ⟨C, a, a0, h⟩ := c.exists_like
  have h := Like.derived (F := ⟨L, c.A⟩) h d
  obtain ⟨D, key⟩ := (PrimeDivisors.InheritsDistanceBounds.derived (D := c.toPrimeDivisors) (F := ⟨L, c.A⟩) .self d).congruent π.pos_pos
  exact ⟨⟨D, G.A, (h.ht_le · |>.1), by simp [h.rk_eq], h.uniformContinuous c.uniformContinuous, ⟨C, (h.ht_le · |>.2)⟩,
    fun ε e => (c.congruent ε e).imp fun h H => ⟨H.1, H.2.mono fun p => key H.1⟩, h.exists_le_ht a0⟩, rfl⟩

variable {𝒰 : Ultrafilter ℕ} (Λ : ModelUltralimit 𝒰 (fun _ => L) (fun _ => 1) L') {A : Z → L'.Sub Unit} (t : ∀ z, Λ.To (fun _ => c.A z) (A z))

theorem on_limit {S : Set Site} (s : S.Countable) {X : ℕ → L.Sub Unit} {Y} (t : Λ.To X Y) (o : ∀ n, On S (X n)) : On S Y :=
  (on_iff s).2 fun g hg => ((Λ.to_perm g t).congr (.of_forall fun n => On.fixed (o n) hg)).unique t

include t

theorem congruences {S : Set Site} (s : S.Countable) (o : ∀ z, On S (c.A z)) : Congruences S A := fun ε e => by
  obtain ⟨a, a0, V, u, apart, H⟩ := c.exists_divisors e
  choose V0 deg far con using H
  obtain ⟨C, hC⟩ := c.ht_le
  choose V' term pos deg' using fun i => Λ.exists_div_of_tendsto (V := fun n => V (Nat.pair i n)) (C := a) (fun _ => V0 _) (by simp [deg])
  have low i z : Tendsto (fun n => C * Z.exp (z / u (Nat.pair i n))) 𝒰 (𝓝 0) := by
    have : Tendsto (fun n => Z.pos (u (Nat.pair i n))) 𝒰 atTop :=
      tendsto_atTop_mono (fun n => le_trans (mod_cast Nat.right_le_pair i n) (far _)) (tendsto_natCast_atTop_atTop.mono_left Λ.le_atTop)
    simpa [div_eq_mul_inv] using! ((Real.tendsto_exp_atTop.comp this).inv_tendsto_atTop.const_mul (Z.exp z)).const_mul C
  choose Y y using fun i z => Λ.exists_lim (X := fun n => c.A (z / u (Nat.pair i n))) <| .of_ht_le (C := 1) <|
    ((low i z).eventually_le_const one_pos).mono fun n l => ⟨c.bdl _, by simpa using (hC _).trans l⟩
  refine ⟨a, a0, fun n => ⟨(V' ·), (Y ·), fun i j ne => Λ.div_ext fun n => ?_, fun i => ⟨pos _, (deg' _).ge, fun z => ⟨?_, ?_, ?_, ?_⟩⟩⟩⟩
  · simpa [term] using apart (by simpa [Fin.val_inj])
  · exact neutral_iff_le.2 ((y i z).ht_le_of_tendsto (.of_forall fun n => ⟨c.bdl _, by simpa using hC _⟩) (low i z))
  · exact on_limit Λ s (y i z) fun _ => o _
  · exact tendsto_nhds_unique (y i z).tendsto_rk ((t z).tendsto_rk.congr fun n => (c.rk_eq _).trans (c.rk_eq _).symm)
  · exact le_of_tendsto' ((t z).tendsto_distAt (y i z) (by simp [deg', a0.ne', (Z.exp_pos z).ne'])) fun n => by simpa [term] using con _ z

theorem linear : Family.Linear ⟨L', A⟩ := by
  obtain ⟨c', rfl⟩ : ∃ c' : AnyCode L' π, c'.A = A := c.derived (.copies Λ t)
  obtain ⟨S, s, o⟩ := exists_on_of_continuous c.uniformContinuous.continuous
  have o' z := on_limit Λ s (t z) fun _ => o z
  have r1 : rk (c'.A 1) < 1 := not_le.1 fun l => by
    obtain ⟨a, p, H⟩ := c'.le_ht
    exact p.not_ge (by simpa using H 1 ⊤ Bdl.top (by rwa [eq_of_le_of_rk_le (a := c'.A 1) le_top (by simpa), dist_self]))
  refine ⟨c'.bdl, c'.rk_eq, c'.uniformContinuous, c'.ht_le, c'.le_ht, S, s, o', fun δ d => ?_⟩
  obtain ⟨C, -, H⟩ := (c.congruences Λ t s o).exists_neutral o' c'.bdl c'.ht_le.choose_spec c'.rk_eq r1 d
  exact ⟨C, fun s g z ξ R hg hξ hR hz => (H s g z ξ R hg hξ hR hz).imp fun _ h => ⟨h.1, h.2.2⟩⟩

end AnyCode
end GaussianFoundations
end
end

-- CodesAndCurves/SymmetricFamilies.lean
section
noncomputable section
namespace GaussianFoundations.Probe
open Filter Topology Lin.Sub RiemannRochFamily
variable {Z : Flow} {L K : Lin} [World L] [World K] {P : Class L} {b b' : Bounds Z} {A : Z → L.Sub Unit} {A' : Z → K.Sub Unit} {ψ : Emb L K}
  {F G : Family Z}

theorem roomy_neutral : Roomy (Neutral : Class L) := ⟨by simp, fun ι _ _ => (World.exists_packing ι).imp fun _ h => ⟨h.1, h.2, h.2⟩⟩

theorem roomy_constants (C : Constants L) : Roomy C.toClass :=
  ⟨fun g _ => C.ample.perm g, fun ι _ _ => (C.ample.packing ι).imp fun _ h => ⟨h.1, C.neutral h.2, h.2⟩⟩

theorem Roomy.image (h : Roomy P) (hψ : Equivariant ψ) (n : ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, Neutral X → Neutral (ψ X)) :
    Roomy (P.image ψ.toHom) :=
  ⟨fun g _ ⟨X, p, e⟩ => ⟨_, h.perm g X p, e ▸ hψ g X⟩, fun ι _ _ => have ⟨Φ, a, b, c⟩ := h.packing ι; ⟨_, a.hom _, n b, Φ, c, rfl⟩⟩

theorem rk_members_map (ψ : Emb L K) (hψ : Equivariant ψ) {n} (g : Fin n → _) (z X) :
    rk (members (fun z => ψ (A z)) g z ⊓ ψ X) = rk (members A g z ⊓ X) := by
  rw [← ψ.rk_eq, ψ.map_inf, ψ.map_pi]; simp only [hψ _]

theorem Twin.neutral (t : Twin ψ P A A') (hψ : Equivariant ψ) (n : ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, Neutral X → Neutral (ψ X))
    (hP : Roomy P) (h : Rich b P A) (h' : Rich b' (P.image ψ.toHom) A') : Twin ψ Neutral A A' := by
  have back : Twin (.id K) (P.image ψ.toHom) A' fun z => ψ (A z) := by
    rintro m g z _ ⟨X, p, rfl⟩; exact (rk_members_map ψ hψ ..).trans (t m g z X p).symm
  exact fun m g z X nX => ((back.rk_le (fun _ _ => rfl) h' (hP.image hψ n) g z (n nX)).trans_eq (rk_members_map ψ hψ ..)).antisymm
    (t.rk_le hψ h hP g z nX)

def Symmetric (P : Class L) (A : Z → L.Sub Unit) : Prop :=
  ∀ (u : Z) (n : ℕ) (g : Fin n → Equiv.Perm Site) z X, P X → rk (members A g (z · * u) ⊓ X) = rk (members A g z ⊓ X)

namespace Symmetric

theorem neutral (s : Symmetric P A) (h : Rich b P A) (hP : Roomy P) : Symmetric Neutral A := fun u n g z X nX =>
  have k u z := Twin.rk_le (ψ := .id L) (A' := fun z => A (z * u)) (s u) (fun _ _ => rfl) h hP g z nX
  le_antisymm (by simpa [members] using k u⁻¹ (z · * u)) (k u z)

theorem map (s : Symmetric Neutral A) (h : Rich b Neutral A) (φ : Ext L K) : Symmetric Neutral fun z => φ (A z) := by
  refine neutral (P := Neutral.image φ.toHom) ?_ (h.map φ fun X n => ⟨X, n, rfl⟩) (roomy_neutral.image (ψ := φ.toEmb) φ.map_perm φ.neutral_iff.2)
  rintro u n g z _ ⟨X, p, rfl⟩
  simpa only [rk_members_map φ.toEmb φ.map_perm] using s u n g z X p

theorem of_hull (s : Symmetric Neutral A) (φ : Ext L K) (h : Rich b Neutral fun z => φ (A z))
    (hull : ∀ {R : L.Sub Unit} {a m : ℝ}, 0 ≤ a → (∀ X, Neutral X → rk X - a * exc X R ≤ m) → ∀ X, Neutral X → rk X - a * exc X (φ R) ≤ m) :
    Symmetric Neutral fun z => φ (A z) := by
  have t u : Twin (.id K) (Neutral.image φ.toHom) (fun z => φ (A z)) fun z => φ (A (z * u)) := by
    rintro n g z _ ⟨X, p, rfl⟩
    exact (rk_members_map φ.toEmb φ.map_perm ..).trans ((s u n g z X p).trans (rk_members_map φ.toEmb φ.map_perm ..).symm)
  have old : (Neutral.image φ.toHom).adjoin (fun p : Equiv.Perm Site × Z => perm p.1 (φ (A p.2))) ≤ Class.image φ.toHom ⊤ :=
    Class.adjoin_le.2 ⟨fun _ _ _ ⟨X, _, e⟩ => ⟨X, trivial, e⟩, fun p => ⟨_, trivial, φ.map_perm ..⟩⟩
  intro u n g z X nX
  suffices k : ∀ u z, rk (members (fun z => φ (A z)) g z ⊓ X) ≤ rk (members (fun z => φ (A (z * u))) g z ⊓ X) from
    le_antisymm (by simpa [members] using k u⁻¹ (z · * u)) (k u z)
  refine fun u z => (t u).rk_le_of_descent (fun _ _ => rfl) h (roomy_neutral.image (ψ := φ.toEmb) φ.map_perm φ.neutral_iff.2) roomy_neutral
    (fun _ _ _ ⟨_, n, e⟩ => e ▸ φ.neutral_iff.2 n) (fun E R nE q ρ r e => ?_) g z nX
  obtain ⟨R, -, rfl⟩ := old q
  let f (X : {X : L.Sub Unit // Neutral X}) := rk X.1 - ρ⁻¹ * exc X.1 R
  have bdd : BddAbove (.range f) := ⟨1, Set.forall_mem_range.2 fun X => (sub_le_self _ (by simp [r])).trans (rk_le_one _)⟩
  have : Nonempty {X : L.Sub Unit // Neutral X} := ⟨⊥, Neutral.bot⟩
  obtain ⟨⟨Y, nY⟩, best⟩ := exists_lt_of_lt_ciSup (sub_lt_self (⨆ X, f X) (lt_min r one_pos))
  have zero : 0 ≤ ⨆ X, f X := le_ciSup_of_le bdd ⟨⊥, Neutral.bot⟩ (by simp [f, exc])
  have up := hull (inv_nonneg.2 r.le) (fun X n => le_ciSup bdd ⟨X, n⟩) (E ⊔ φ Y) (Neutral.sup nE (φ.neutral_iff.2 nY))
  have sum := mul_le_mul_of_nonneg_left ((excess_sup_le₂ E (φ Y) (φ R)).trans (add_le_add e (φ.excess_hom_eq ..).le)) (inv_nonneg.2 r.le)
  rw [mul_add, sq, inv_mul_cancel_left₀ r.ne'] at sum
  change _ < rk Y - ρ⁻¹ * exc Y R at best
  have : exc Y R ≤ ρ * 2 := (inv_mul_le_iff₀ r).1 (by linarith [min_le_right ρ 1, rk_le_one Y])
  refine ⟨φ Y, ⟨Y, nY, rfl⟩, ?_⟩
  rw [φ.excess_hom_eq, exc, φ.rk_eq]; linarith [min_le_left ρ 1]

theorem tendsto_rk {𝒰 L c} [∀ n, World (L n)] (Λ : ModelUltralimit 𝒰 L c K) {A : ∀ n, Z → (L n).Sub Unit} (t : ∀ z, Λ.To (A · z) (A' z))
    {m} (g : Fin m → _) (z) {X X'} (x : Λ.To X X') : Tendsto (fun n => rk (members (A n) g z ⊓ X n)) 𝒰 (𝓝 (rk (members A' g z ⊓ X'))) :=
  ((Limit.To.pi fun k => Λ.to_perm (g k) (t (z k))).inf x).tendsto_rk

theorem derived (s : Symmetric Neutral F.A) (h : Rich b Neutral F.A) (d : F.Derived G) : Symmetric Neutral G.A := by
  induction d with
  | refl => exact s
  | limit G H ξ Λ d t ih =>
    refine neutral (P := Λ.Strict) (fun u m g z _ ⟨X, x, n⟩ => ?_) (Rich.limit Λ (fun n => h.derived (d n)) (fun _ => rfl) t)
      (roomy_constants Λ.constants)
    have k z := tendsto_rk Λ (A := fun n z => (G n).A (z * Z.real (ξ n))) t g z x
    exact tendsto_nhds_unique (k _) ((k z).congr fun i => (ih i _ m g z _ (n i)).trans ((ih i _ m g _ _ (n i)).trans (ih i u m g z _ (n i))).symm)
  | extension G H φ d _ e ih => exact funext e ▸ ih.map (h.derived d) φ

theorem dist_eq (s : Symmetric Neutral A) {C} (f : b.Fits C A) {Y} (n : Neutral Y) (z) : dist (A z) Y = dist (A 1) Y := by
  have := s z 1 1 1 (pi fun _ => Y) (Neutral.pi fun _ => n)
  suffices dist (members (n := 1) A 1 fun _ => 1 * z) (pi fun _ => Y) = dist (members (n := 1) A 1 1) (pi fun _ => Y) by simpa using this
  rw [dist_eq_two_mul_excess, dist_eq_two_mul_excess, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, ← this]; simp [f.rk_eq]

theorem le_ht (s : Symmetric Neutral A) (h : Rich b P A) {u} (ne : A u ≠ A 1) :
    ∃ a > 0, ∀ z X, Bdl X → dist X (A z) < a → a * Z.exp z ≤ ht X := by
  have e : 0 < dist (A u) (A 1) / 8 := div_pos (dist_pos.2 ne) (by norm_num)
  obtain ⟨c, c0, H⟩ := h.exists_congruences e
  obtain ⟨V, Y, -, H⟩ := H 1
  obtain ⟨V0, l, f, H⟩ := H 0
  have v : PosDiv (V 0) := ⟨V0, c0.trans_le l⟩
  obtain ⟨a, a0, l, l'⟩ := ((eventually_le_nhds e).and (eventually_le_nhds (half_pos (mul_pos v.pos e)))).exists_gt
  refine ⟨a, a0, fun z X hX d => not_lt.1 fun n => ?_⟩
  have w := v.smul (Z.exp_pos z)
  have far : dist (A u) (A 1) / 8 ≤ dist X (Y 0 z) - distAt (Z.exp z • V 0) X (Y 0 z) := by
    linarith [s.dist_eq h.1 (f.neutral z) z, s.dist_eq h.1 (f.neutral z) u, dist_triangle_right (A u) (A 1) (Y 0 z), (H z).2,
      dist_triangle_left (A z) (Y 0 z) X, distAt_triangle w X (A z) (Y 0 z), distAt_le_dist w X (A z)]
  have := (mul_le_mul_of_nonneg_left far w.pos.le).trans (distAt_liouville w.nonneg hX (f.bdl z))
  rw [(f.neutral z).2, map_smul, smul_eq_mul] at this
  linarith [mul_le_mul_of_nonneg_right l' (Z.exp_pos z).le]

theorem linear (s : Symmetric Neutral F.A) (h : Rich b Neutral F.A) (inj : F.A.Injective) : F.Linear :=
  h.linear (s.le_ht h (u := Z.real 1) (inj.ne fun e => by simpa using congrArg Z.pos e))

theorem exists_curve (s : Symmetric Neutral F.A) (h : Rich b Neutral F.A) (inj : F.A.Injective) (G : F.Solution) [Sheaves G.L] [Places G.L] :
    ∃ c : Curve G.L Z, c.C = G.Λ.constants ∧ c.A = G.A ∧ (b.Lipschitz → c.Lipschitz) :=
  (h.solution G).exists_curve (h.injective (h.solution G).1 inj) G.sections.some fun u n g z X c =>
    s.derived h G.derived u n g z X (G.Λ.constants.neutral c)

end Symmetric
end GaussianFoundations.Probe
end
end

-- CodesAndCurves/Symmetry/Defs.lean
section
namespace GaussianFoundations.Integers
open Filter MeasureTheory Probe

def Classes.Lipschitz {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {ι : Type} [Finite ι]
    (θ : Classes D Z) (A : Z → L.Sub ι) : Prop := ∃ C, ∀ h > 0, ∀ z, ∀ᶠ P in atTop,
  ∫ x in θ.givenSet, thickDist D x (h * Z.exp z) (A z) (A (z * (θ.cls x)⁻¹)) ∂window D θ.length P ≤ C * h

class CodesHaveTestExtension : Prop where
  out (L : Lin) [World L] [Sheaves L] [Places L] : ∃ (L' : Lin) (_ : World L') (φ : Ext L L'), φ.Conservative ∧
    ((Neutral : Class L).HasSwaps → (Neutral : Class L').HasSwaps) ∧
    ∀ {D : PrimeDivisors L Nat.Primes} {Z : Flow} (θ : Classes D Z) {A : Z → L.Sub Unit}, θ.IsCode A → FiniteHeight A → symmetries A = .univ →
      ∃ b : Bounds Z, Rich b Neutral (fun z => φ (A z)) ∧ Probe.Symmetric Neutral (fun z => φ (A z)) ∧ (θ.Lipschitz A → b.Lipschitz)

class ReducedFamilies : Prop where
  out {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (θ : Classes D Z) {A : Z → L.Sub Unit} :
    θ.IsCode A → FiniteHeight A → (∃ z, ¬Neutral (A z)) →
    ∃ (Z' Z'' : Flow) (i : Z' →ₜ* Z) (q : Z'.Hom Z'') (ρ : Acts Z' (fieldOf A)) (A' : Z'' → L.Sub Unit),
      Function.Injective i ∧ (∀ u, Z.pos (i u) = Z'.pos u) ∧ Set.range i = symmetries A ∧ (∀ u, q u = 1 ↔ ∀ z, A (z * i u) = A z) ∧
      (∀ u z, ρ u (A z) = A (z * i u)) ∧ (∀ u z, ρ u (A' z) = A' (z * q u)) ∧ fieldOf A' = fieldOf A ∧ A'.Injective ∧
      ∃ (L' : Lin) (_ : World L') (φ : Ext L L') (b : Bounds Z''), Rich b Neutral (fun z => φ (A' z)) ∧
        Probe.Symmetric Neutral (fun z => φ (A' z)) ∧ φ.Conservative ∧ ((Neutral : Class L).HasSwaps → (Neutral : Class L').HasSwaps) ∧
        (θ.Lipschitz A → b.Lipschitz)

end GaussianFoundations.Integers
end

-- CodesAndCurves/Symmetry/MeanCrossingRule.lean
section
noncomputable section
namespace GaussianFoundations.Integers.Symmetry
open Lin.Sub Filter Topology MeasureTheory Places Sheaf
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z Z' : Flow} {D : PrimeDivisors L Nat.Primes} {ℓ m m' C C' h : ℝ} {S : Set (PrimePlace L)}
  {f f' : PrimePlace L → ℝ}

def MeanLe (D : PrimeDivisors L Nat.Primes) (ℓ : ℝ) (S : Set (PrimePlace L)) (f : PrimePlace L → ℝ) (m : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ P in atTop, ∃ g, IntegrableOn g S (window D ℓ P) ∧ f ≤ g ∧ ∫ x in S, g x ∂window D ℓ P ≤ m + ε

namespace MeanLe

theorem zero (p : 0 ≤ m) : MeanLe D ℓ S 0 m := fun ε e => .of_forall fun _ => ⟨0, integrableOn_zero, le_rfl, by simp; positivity⟩

theorem mono (H : MeanLe D ℓ S f m) (l : f' ≤ f) (k : m ≤ m') : MeanLe D ℓ S f' m' := fun ε e =>
  (H ε e).mono fun _ ⟨g, i, a, b⟩ => ⟨g, i, l.trans a, by linarith⟩

theorem add (H : MeanLe D ℓ S f m) (H' : MeanLe D ℓ S f' m') : MeanLe D ℓ S (f + f') (m + m') := fun ε e => by
  filter_upwards [H _ (half_pos e), H' _ (half_pos e)] with P ⟨g, i, a, b⟩ ⟨g', i', a', b'⟩
  exact ⟨_, i.add i', add_le_add a a', by rw [integral_add' i i']; linarith⟩

theorem mul (H : MeanLe D ℓ S f m) (p : 0 ≤ C) : MeanLe D ℓ S (C * f ·) (C * m) := fun ε e => by
  obtain ⟨δ, d, l⟩ := exists_pos_mul_lt e C
  filter_upwards [H δ d] with P ⟨g, i, a, b⟩
  exact ⟨_, i.const_mul C, fun x => mul_le_mul_of_nonneg_left (a x) p, by rw [integral_const_mul]; nlinarith⟩

theorem of_near (H : MeanLe D ℓ S f' m) (s : MeasurableSet S) (one : f ≤ 1) (p : 0 ≤ f') {δ : ℝ} (d : 0 < δ)
    (small : ∀ᶠ P in atTop, window D ℓ P {x ∈ S | f' x + δ < f x} ≤ .ofReal δ) : MeanLe D ℓ S f (m + (Real.log 4 * Real.exp ℓ + 1) * δ) := by
  intro ε e
  filter_upwards [H ε e, small] with P ⟨g, i, a, b⟩ small
  obtain ⟨T, sub, t, eq⟩ := exists_measurable_superset ((window D ℓ P).restrict S) {x | f' x + δ < f x}
  rw [Measure.restrict_apply' s (t := {x | f' x + δ < f x}), Set.inter_comm] at eq
  have h₁ : ((window D ℓ P).restrict S).real T ≤ δ := ENNReal.toReal_le_of_le_ofReal d.le (eq.trans_le small)
  have h₂ : (window D ℓ P).real S ≤ Real.log 4 * Real.exp ℓ :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) ((window_le fun _ _ => prob_le_one).trans (mul_one _).le)
  have j (c : ℝ) : IntegrableOn (fun _ => c) S (window D ℓ P) := integrable_const c
  refine ⟨_, (i.add (j δ)).add ((j 1).indicator t), fun x => ?_, ?_⟩
  · by_cases k : x ∈ T <;> simp [k]
    exacts [by linarith [a x, show f x ≤ 1 from one x, show 0 ≤ f' x from p x],
      by linarith [a x, show f x ≤ f' x + δ from not_lt.1 fun l => k (sub l)]]
  · rw [integral_add' (i.add (j δ)) ((j 1).indicator t), integral_add' i (j δ), setIntegral_const, integral_indicator_const _ t]
    simp only [smul_eq_mul]; nlinarith

theorem of_most (s : MeasurableSet S) (one : f ≤ 1) (H : ∀ δ > 0, ∃ f' ≥ 0, MeanLe D ℓ S f' m ∧ ∀ᶠ x in most D, x ∈ S → f x ≤ f' x + δ) :
    MeanLe D ℓ S f m := fun ε e => by
  obtain ⟨δ, d, l⟩ := exists_pos_mul_lt e (Real.log 4 * Real.exp ℓ + 1)
  obtain ⟨f', p, H, k⟩ := H δ d
  simpa using H.of_near s one p d (by simpa using ENNReal.tendsto_nhds_zero.1 (most_iff.2 k ℓ) (.ofReal δ) (by simpa)) _ (sub_pos.2 l)

theorem integral_le (H : MeanLe D ℓ S f m) (p : 0 ≤ f) (l : m < m') : ∀ᶠ P in atTop, ∫ x in S, f x ∂window D ℓ P ≤ m' :=
  (H _ (sub_pos.2 l)).mono fun _ ⟨_, i, a, b⟩ => (integral_mono_of_nonneg (.of_forall p) i (.of_forall a)).trans (by simpa using b)

end MeanLe

variable (θ : Classes D Z) {θ' : Classes D Z'} {A A' : Z → L.Sub Unit} {z : Z}

def crossing (A : Z → L.Sub Unit) (h : ℝ) (z : Z) (x : PrimePlace L) : ℝ := thickDist D x (h * Z.exp z) (A z) (A (z * (θ.cls x)⁻¹))

def Lip (C : ℝ) (A : Z → L.Sub Unit) : Prop := ∀ h > 0, ∀ z, MeanLe D θ.length θ.givenSet (crossing θ A h z) (C * h)

variable {θ}

theorem crossing_nonneg : 0 ≤ crossing θ A h z := fun _ => locDist_nonneg ..

theorem crossing_le_one : crossing θ A h z ≤ 1 := fun _ =>
  (locDist_le ..).trans ((dist_eq_rk ..).trans_le ((sub_le_self _ (rk_nonneg _)).trans (rk_le_one _)))

theorem integrable_crossing (c : Continuous A) (μ : Measure (PrimePlace L)) [IsFiniteMeasure μ] : Integrable (crossing θ A h z) μ :=
  .of_mem_Icc 0 1 (measurable_locDist' (X := fun _ => A z) continuous_const c measurable_snd (measurable_depth.const_mul _)
    (θ.measurable.inv.const_mul z)).aemeasurable (.of_forall fun x => ⟨crossing_nonneg x, crossing_le_one x⟩)

theorem meanLe_of_crosses (c : θ.Crosses A) (e : 0 < m) : ∃ h > 0, ∀ z, MeanLe D θ.length θ.givenSet (crossing θ A h z) m := by
  obtain ⟨δ, d, l⟩ := exists_pos_mul_lt e (Real.log 4 * Real.exp θ.length + 1)
  obtain ⟨h, p, H⟩ := c δ d
  exact ⟨h, p, fun z => ((MeanLe.zero le_rfl).of_near θ.measurableSet crossing_le_one le_rfl d (by simpa [crossing] using H z)).mono le_rfl (by linarith)⟩

theorem crosses_iff (c : Continuous A) :
    θ.Crosses A ↔ ∀ ε > 0, ∃ h > 0, ∀ z, ∀ᶠ P in atTop, ∫ x in θ.givenSet, crossing θ A h z x ∂window D θ.length P ≤ ε := by
  refine ⟨fun H ε e => (meanLe_of_crosses H (half_pos e)).imp fun h ⟨p, H⟩ => ⟨p, fun z => (H z).integral_le crossing_nonneg (half_lt_self e)⟩,
    fun H ε e => (H _ (mul_pos e e)).imp fun h ⟨p, H⟩ => ⟨p, fun z => (H z).mono fun P l => ?_⟩⟩
  have := le_of_mul_le_mul_left ((mul_meas_ge_le_integral_of_nonneg (.of_forall crossing_nonneg) (integrable_crossing c _) ε).trans l) e
  rw [measureReal_restrict_apply' θ.measurableSet] at this
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal (this.trans' (measureReal_mono fun x m => ⟨m.2.le, m.1⟩))

theorem lipschitz_iff (c : Continuous A) : θ.Lipschitz A ↔ ∃ C > 0, Lip θ C A :=
  ⟨fun ⟨C, H⟩ => ⟨max C 1, by positivity, fun h p z ε e => (H h p z).mono fun _ l =>
    ⟨_, integrable_crossing c _, le_rfl, l.trans (by nlinarith [le_max_left C 1])⟩⟩,
    fun ⟨C, _, H⟩ => ⟨C + 1, fun h p z => (H h p z).integral_le crossing_nonneg (by linarith)⟩⟩

theorem locDist_inf {X Y Q : L.Sub Unit} (x : Bdl X) (y : Bdl Y) (q : Bdl Q) (i : Indep Q X) (j : Indep Q Y) (v a) :
    locDist v a (X ⊓ Q) (Y ⊓ Q) = rk Q * locDist v a X Y := by
  have e a : sumRk v a (X ⊓ Q) (Y ⊓ Q) = rk Q * sumRk v a X Y := by
    have i := apart_sheaf i
    have j := apart_sheaf j
    rw [sumRk_eq v a x y, sumRk_eq v a (Bdl.inf x q) (Bdl.inf y q), ← tail_sheaf_smul q (i.sup_right j), i.smul_sup j, sheaf_smul i, sheaf_smul j,
      pow_unit, sheaf_inf x q, sheaf_inf y q]
  simp only [locDist_eq, locRk, e, intervalIntegral.integral_const_mul, i.symm.rk_inf, j.symm.rk_inf]; ring

namespace Lip

theorem mono (H : Lip θ C A) (l : C ≤ C') : Lip θ C' A := fun h p z => (H h p z).mono le_rfl (by gcongr)

theorem const (X) : Lip θ 0 fun _ => X := fun h _ _ => (MeanLe.zero le_rfl).mono (fun _ => (locDist_le ..).trans (dist_self X).le) (zero_mul h).ge

theorem moved (H : Lip θ C A) (c : UniformContinuous A) {i} (m : Moved θ i θ') {g} (e : Z.pos g = 0) : Lip θ' C fun u => A (g * i u) := by
  intro h p u
  rw [m.givenSet, m.length]
  refine .of_most θ.measurableSet crossing_le_one fun δ d => ⟨_, crossing_nonneg, H h p (g * i u), (m.thickDist_le c d).mono fun x l k => ?_⟩
  exact (l k ..).trans_eq (by simp [crossing, Flow.exp, e, m.pos])

theorem inf (H : Lip θ C A) (b : ∀ z, Bdl (A z)) {Q : L.Sub Unit} (q : Bdl Q) (i : ∀ z, Indep Q (A z)) : Lip θ (rk Q * C) fun z => A z ⊓ Q :=
  fun h p z => ((H h p z).mul (rk_nonneg Q)).mono (fun _ => (locDist_inf (b _) (b _) q (i _) (i _) ..).le) (mul_assoc ..).ge

theorem sup (H : Lip θ C A) (H' : Lip θ C' A') (c : θ.IsCode A) (c' : θ.IsCode A') : Lip θ (C + C') fun z => A z ⊔ A' z := by
  refine fun h p z => .of_most θ.measurableSet crossing_le_one fun δ d =>
    ⟨_, add_nonneg crossing_nonneg crossing_nonneg, add_mul C C' h ▸ (H h p z).add (H' h p z), ?_⟩
  have p := mul_pos p (Z.exp_pos z)
  filter_upwards [most_depth_pos D, ((c.prod c').tendsto_loss (K := ker (.fst + .snd)) p (by (repeat' with_reducible (first | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro) | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2)))) z).eventually_le_const d] with x q s _
  simp only [crossing, Lin.Sub.sup_eq_map]
  exact (locDist_map_le _ _ _ (mul_pos p q) _).trans (add_le_add (locDist_prod ..).le s)

theorem of_near (H : ∀ ε > 0, ∃ A', Lip θ C A' ∧ ∀ z, dist (A z) (A' z) ≤ ε) : Lip θ C A := fun h p z =>
  .of_most θ.measurableSet crossing_le_one fun δ d =>
    have ⟨_, H, l⟩ := H _ (half_pos d)
    ⟨_, crossing_nonneg, H h p z, .of_forall fun _ _ => (locDist_le_add ..).trans (add_le_add le_rfl ((add_le_add (l _) (l _)).trans (add_halves δ).le))⟩

end Lip
end GaussianFoundations.Integers.Symmetry
end
end

-- CodesAndCurves/Symmetry/RichCodes.lean
section
noncomputable section
namespace GaussianFoundations.Integers.Symmetry
open Lin.Sub Filter Topology MeasureTheory Places Probe
variable {L : Lin} [World L] {Z : Flow} {A : Z → L.Sub Unit}

theorem symmetric (h : symmetries A = .univ) : Probe.Symmetric Neutral A := fun u n g z K k => by
  have e (K) (k : Neutral K) := mem_symmetries_iff.1 (h.ge (Set.mem_univ u)) _ ⟨n, g, z, K, k, rfl⟩
  simp only [mul_one] at e
  simp only [rk_inf_eq_dist, members, e K k]; simp only [← dist_bot, e ⊥ (Class.bot _)]

theorem exists_shape (c : Continuous A) (f : FiniteHeight A) (h : symmetries A = .univ) : ∃ (b : Shape Z) (C : ℝ), b.Fits C A := by
  obtain ⟨S, s, on⟩ := exists_on_of_continuous c
  obtain ⟨C, f⟩ := f
  choose τ _ gen using Set.eq_univ_iff_forall.1 h
  exact ⟨⟨S, s, rk (A 1), fun z => dist (A z) (A 1), tendsto_iff_dist_tendsto_zero.1 (c.tendsto 1)⟩, C, on,
    fun z => by simpa only [gen, one_mul] using (τ z).rk_eq (fieldOf_self A 1),
    fun z z' => by simpa only [gen, one_mul, div_mul_cancel] using (τ z').dist_eq (fieldOf_self A (z / z')) (fieldOf_self A 1),
    fun z => (f z).1, fun z => (f z).2⟩

theorem tendsto_sum_sq (ℓ) : Tendsto (fun P => ∑ p ∈ primesIn ℓ P, (Real.log p / p) ^ 2) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun _ l => .of_forall fun _ => l.trans_le (by positivity), fun ε e => ?_⟩
  obtain ⟨δ, d, l⟩ := exists_pos_mul_lt e (Real.log 4 * Real.exp ℓ)
  filter_upwards [eventually_primesIn (((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp tendsto_log_prime).eventually_le_const d) ℓ] with P h
  refine lt_of_le_of_lt ?_ l
  grw [← sum_primesIn_le ℓ P, Finset.sum_mul]
  exact Finset.sum_le_sum fun p m => (sq _).trans_le <| mul_le_mul_of_nonneg_left
    (by simpa [Real.exp_neg, Real.exp_log (prime_pos p), div_eq_mul_inv] using h p m) (weight_pos p).le

variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {θ : Classes D Z}

theorem integral_window {ℓ P S} {f : PrimePlace L → ℝ} (s : MeasurableSet S) (i : Integrable f (window D ℓ P)) :
    ∫ x in S, f x ∂window D ℓ P = ∑ p ∈ primesIn ℓ P, Real.log p / p * ∫ v in Prod.mk p ⁻¹' S, order (D.div p) v * f (p, v) := by
  have e : window D ℓ P = ∑ p ∈ primesIn ℓ P, ENNReal.ofReal (Real.log p / p) • (placesOver D p).map (Prod.mk p) := by
    ext; simp [window_apply, (measurableEmbedding_prodMk_left _).map_apply, Set.preimage]
  have i := i.indicator s
  rw [e] at i
  rw [← integral_indicator s, e, integral_finsetSum_measure (integrable_finsetSum_measure.1 i)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal (weight_pos p).le, (measurableEmbedding_prodMk_left _).integral_map, integral_placesOver,
    ← integral_indicator (measurable_prodMk_left s)]
  simp only [Set.indicator_mul_right]; rfl

theorem exists_spread (c : θ.IsCode A) (f : FiniteHeight A) (sym : symmetries A = .univ) :
    ∃ b : Bounds Z, b.Fits b.height A ∧ (θ.Lipschitz A → b.Lipschitz) ∧ Nonempty (Spread b A Nat.Primes) := by
  have cont := c.1.continuous
  obtain ⟨b, C, f⟩ := exists_shape cont f sym
  obtain ⟨h, lip, H⟩ : ∃ h : ℝ → ℝ, (θ.Lipschitz A → ∃ C > 0, ∀ ε, h ε = ε / C) ∧
      ∀ ε > 0, 0 < h ε ∧ ∀ z, MeanLe D θ.length θ.givenSet (crossing θ A (h ε) z) ε := by
    by_cases l : θ.Lipschitz A
    · obtain ⟨C, p, H⟩ := (lipschitz_iff cont).1 l
      exact ⟨(· / C), fun _ => ⟨C, p, fun _ => rfl⟩, fun ε e => ⟨div_pos e p, fun z => (H _ (div_pos e p) z).mono le_rfl (mul_div_cancel₀ _ p.ne').le⟩⟩
    · choose! h H using fun ε => meanLe_of_crosses (m := ε) c.crosses
      exact ⟨h, (absurd · l), H⟩
  obtain ⟨a, a0, heavy⟩ : ∃ a > 0, ∀ᶠ P in atTop, a ≤ (window D θ.length P).real θ.givenSet := by
    obtain ⟨_, p, h⟩ := θ.heavy
    obtain ⟨a, -, p, l⟩ := ENNReal.lt_iff_exists_real_btwn.1 p
    exact ⟨a, by simpa using p, h.mono fun _ h => (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 (l.le.trans h)⟩
  obtain ⟨T, le, eq⟩ : ∃ T : ℝ → ℝ, (∀ P, a ≤ T P) ∧ ∀ᶠ P in atTop, T P = (window D θ.length P).real θ.givenSet :=
    ⟨_, fun _ => le_max_left .., heavy.mono fun _ => max_eq_right⟩
  have T0 P := a0.trans_le (le P)
  have w P (p : Nat.Primes) := (div_pos (weight_pos p) (T0 P)).le
  let V P (p : Nat.Primes) := (Real.log p / p / T P) • D.div p
  have sum P (f : PrimePlace L → ℝ → ℝ) (i : Integrable (fun x => f x (depth D x / T P)) (window D θ.length P)) :
      ∑ p ∈ primesIn θ.length P, ∫ v in Prod.mk p ⁻¹' θ.givenSet, order (V P p) v * f (p, v) (order (V P p) v) =
        (∫ x in θ.givenSet, f x (depth D x / T P) ∂window D θ.length P) / T P := by
    rw [integral_window θ.measurableSet i, Finset.sum_div]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [mul_div_right_comm, ← integral_const_mul]
    exact integral_congr_ae (ae_restrict_of_ae ((order_smul (D.div_nonneg p) (w P p)).mono fun v e => by
      simp only [V, e, depth, mul_div_right_comm, mul_assoc]))
  refine ⟨⟨b, C, _, Z.isCompact_setOf_pos_mem_Icc (-θ.length) 0, fun ε => h (ε * a) * a, fun e => mul_pos (H _ (mul_pos e a0)).1 a0⟩, f, fun l => ?_,
    ⟨primesIn θ.length, V, fun _ p => Prod.mk p ⁻¹' θ.givenSet, fun P p v => (θ.cls (p, v))⁻¹ * Z.real P, fun P p => smul_nonneg (w P p) (D.div_nonneg p),
    fun _ _ _ _ n => smul_inf_smul (w ..) (w ..) (D.div_inf n), fun _ _ => measurable_prodMk_left θ.measurableSet,
    fun _ _ => (θ.measurable.comp measurable_prodMk_left).inv.mul_const _, fun v m => ?_, ⟨θ.length, fun P P' l => ?_⟩, ?_, ?_, fun ε e z η l => ?_⟩⟩
  · obtain ⟨C, p, e⟩ := lip l
    exact ⟨C / a / a, by positivity, fun ε => by simp only [e]; field_simp⟩
  · obtain ⟨_, _⟩ := mem_primesIn.1 m
    simp [θ.pos_cls]; constructor <;> linarith
  · exact Finset.disjoint_left.2 fun p m m' => (mem_primesIn.1 m).2.not_ge (le_trans l (mem_primesIn.1 m').1)
  · refine squeeze_zero (fun _ => by positivity) (fun P => ?_) (by simpa only [zero_div] using (tendsto_sum_sq θ.length).div_const (a ^ 2))
    simp only [V, map_smul, D.divisorDegree_div, smul_eq_mul, mul_one, div_pow _ (T P), ← Finset.sum_div]
    gcongr; exact le P
  · filter_upwards [eq] with P e
    simpa [← e, (T0 P).ne'] using sum P 1 (integrable_const (1 : ℝ))
  · obtain ⟨p, H⟩ := H _ (mul_pos e a0)
    filter_upwards [(H z).integral_le crossing_nonneg (mul_lt_mul_of_pos_right l a0)] with P k
    have := sum P fun x t => locDist x.2 (h (ε * a) * a * Z.exp z * t) (A z) (A (z * (θ.cls x)⁻¹))
    simp only [show ∀ t, h (ε * a) * a * Z.exp z * (t / T P) = h (ε * a) * (a / T P) * Z.exp z * t from fun _ => by ring] at this
    simp only [Z.real_neg, ← mul_assoc z, mul_inv_cancel_right]
    rw [this (integrable_crossing cont _), div_le_iff₀ (T0 P)]
    refine le_trans (integral_mono (integrable_crossing cont _) (integrable_crossing cont _) fun x => thickDist_mono x _ _ ?_)
      (k.trans (mul_le_mul_of_nonneg_left (le P) (e.trans l).le))
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right p.le (div_le_one_of_le₀ (le P) (T0 P).le)) (Z.exp_pos z).le

theorem codesHaveTestExtension_holds [HasCuts] : CodesHaveTestExtension := by
  refine ⟨fun L _ _ _ => ?_⟩
  obtain ⟨L₁, _, ⟨cuts⟩⟩ := HasCuts.out L
  obtain ⟨L', _, ⟨Λ⟩⟩ := Limit.exists_power L₁
  have k := (Λ.keeps.conservative Λ.natural).comp cuts.conservative
  refine ⟨L', _, Λ.emb.comp cuts.φ, k, fun h => Λ.hasSwaps_neutral fun _ => cuts.hasSwaps h, fun θ A c f sym => ?_⟩
  obtain ⟨b, fits, lip, ⟨s⟩⟩ := exists_spread c f sym
  obtain ⟨W⟩ := HasCuts.windows cuts fits s
  have rich := W.rich (fits.map cuts.φ) ⟨Λ.toEquivariantLimit, Nat.hyperfilter_le_atTop⟩ fun _ => Λ.to_emb _
  exact ⟨b, rich, (symmetric sym).of_hull (Λ.emb.comp cuts.φ) rich k.hull, lip⟩

end GaussianFoundations.Integers.Symmetry
end
end

-- CodesAndCurves/Symmetry/ReducedFamily.lean
section
noncomputable section
namespace GaussianFoundations.Integers.Symmetry
open Lin.Sub Filter Topology MeasureTheory Galois
open Function (surjInv surjInv_eq)
open GaussianFoundations.Flag (lub le_lub lub_le tendsto_lub)
variable {L : Lin} [World L] {ι : Type} [Finite ι] {Z Z' : Flow} {A : Z → L.Sub Unit}

theorem lub_mem {P : Class L} (c : P.Closed) {X : ℕ → L.Sub Unit} (h : ∀ n, P (X n)) : P (lub X) :=
  c.of_tendsto (tendsto_lub X) (.of_forall fun _ => P.finsetSup fun n _ => h n)

theorem exists_parts {S : Set Site} (c : S.Countable) : ∃ Q : ℕ → L.Sub Unit, (∀ n, Neutral (Q n)) ∧ (∀ n, On Sᶜ (Q n)) ∧ (∀ s, ∑ n ∈ s, rk (Q n) ≤ 1) ∧
    ∀ (X : ℕ → L.Sub Unit) (F : SubField L), constants L ≤ F → (∀ n, On S (X n)) → F (lub fun n => X n ⊓ Q n) → ∀ n, F (X n) := by
  obtain ⟨E, scale, neutral, T, t, -, on⟩ := (ample (L := L) le_rfl).exists_scale c
  obtain ⟨g, copies, off⟩ := exists_copies ℕ Set.countable_empty t c (by simp)
  obtain ⟨r, pos, sum⟩ := (Set.countable_univ (α := ℕ)).exists_pos_forall_sum_le one_half_pos
  simp only [Set.subset_univ, forall_const] at sum
  let Q n := perm (g n) (E (r n))
  have rank n : rk (Q n) = r n := (Emb.rk_eq ..).trans (scale.rk_eq (pos n).le (by simpa using (sum {n}).trans one_half_lt_one.le))
  have neutral n : Neutral (Q n) := (neutral_perm _).2 (neutral _)
  have on n : On (g n '' T) (Q n) := On.image (on _) _
  refine ⟨Q, neutral, fun n => On.compl (on n) (off n), fun s => by simp only [rank]; linarith [sum s], fun X F k x h n => ?_⟩
  let R := lub fun m => if m = n then ⊥ else Q m
  have mem {P : Class L} (c : P.Closed) (h : ∀ m ≠ n, P (Q m)) : P R := lub_mem c fun m => by split; exacts [P.bot, h m ‹_›]
  have small : rk R ≤ 1 / 2 := le_of_tendsto' ((continuous_rk.tendsto _).comp (tendsto_lub _)) fun s =>
    le_trans (by simp) <| (exc_finsetSup_le_sum s (fun m => if m = n then ⊥ else Q m) fun _ => ⊥).trans <|
      (Finset.sum_le_sum fun m _ => by split <;> simp [rank, (pos m).le]).trans (sum s)
  have e : (lub fun n => X n ⊓ Q n) ⊔ R = X n ⊓ Q n ⊔ R := by
    refine le_antisymm (sup_le (lub_le fun m => ?_) le_sup_right) (sup_le_sup_right (le_lub (fun n => X n ⊓ Q n) n) _)
    obtain rfl | ne := eq_or_ne m n
    exacts [le_sup_left, le_sup_of_le_right (le_trans (by simp [ne]) (le_lub _ m))]
  have i : Indep (X n ⊓ Q n) R := ⟨S ∪ g n '' T, (On _).inf (On.inl (x n)) (On.inr (on n)),
    mem (On.closed _) fun m ne => On.compl (on m) ((off m).union_left (copies.pairwise ne.symm))⟩
  refine (ample k).of_inf_pow (On.indep (x n) (on n) (off n)) (fun b => (pos n).ne' (by rw [← rank, b, rk_bot])) ?_
  rw [pow_unit]
  refine (ample k).of_sup_pow i (fun b => by norm_num [b] at small) ?_
  rw [pow_unit, ← e]; exact F.sup h (k (mem closed_neutral fun m _ => neutral m))

def stabiliser (A : Z → L.Sub Unit) : Subgroup Z where
  carrier := {u | ∀ z, A (z * u) = A z}
  one_mem' := by simp
  mul_mem' a b z := by rw [← mul_assoc, b, a]
  inv_mem' {u} a z := by simpa using (a (z * u⁻¹)).symm

theorem stabiliser_le (f : FiniteHeight A) {z} (n : ¬Neutral (A z)) : stabiliser A ≤ Z.ker := by
  obtain ⟨C, f⟩ := f
  have le u (m : u ∈ stabiliser A) : 0 ≤ Z.pos u := not_lt.1 fun l => n <| neutral_iff_le.2 ⟨(f z).1, by
    have t := ((tendsto_pow_atTop_nhds_zero_of_lt_one (Z.exp_pos u).le (Real.exp_lt_one_iff.2 l)).const_mul (Z.exp z)).const_mul C
    rw [mul_zero, mul_zero] at t
    exact ge_of_tendsto' t fun n => by simpa [pow_mem m n z, Flow.exp, Z.pos_mul, Real.exp_nat_mul, Real.exp_add] using (f (z * u ^ n)).2⟩
  exact fun u m => Z.mem_ker.2 (le_antisymm (by simpa using le _ (inv_mem m)) (le u m))

variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {θ : Classes D Z} {θ' : Classes D Z'}

theorem exists_generator (c : θ.IsCode A) (f : FiniteHeight A) {i} (m : Moved θ i θ') (ρ : Acts Z' (fieldOf A)) (gen : ∀ u z, ρ u (A z) = A (z * i u))
    (code : ∀ B : L.Sub Unit, fieldOf A B → θ'.IsCode fun u => ρ u B) :
    ∃ B : L.Sub Unit, fieldOf A B ∧ (∀ F : SubField L, constants L ≤ F → F B → ∀ g, Z.pos g = 0 → F (A g)) ∧ FiniteHeight (fun u => ρ u B) ∧
      (θ.Lipschitz A → θ'.Lipschitz fun u => ρ u B) := by
  have cont := c.1.continuous
  obtain ⟨S, s, on⟩ := exists_on_of_continuous cont
  obtain ⟨Q, neutral, off, sum, parts⟩ := exists_parts (L := L) s
  obtain ⟨g, dense⟩ := TopologicalSpace.exists_dense_seq Z.ker
  let X n := A (g n) ⊓ Q n
  have ind z n := On.indep_compl (on z) (off n)
  have q n := constants_le_fieldOf A (neutral n)
  have x n : fieldOf A (X n) := (fieldOf A).inf (by simp) (q n)
  have xs (s : Finset ℕ) : fieldOf A (s.sup X) := (fieldOf A).finsetSup fun n _ => x n
  have b := lub_mem (fieldOf A).closed x
  have e u n : ρ u (X n) = A (g n * i u) ⊓ Q n := by rw [(ρ u).map_inf (fieldOf_self A _) (q n), gen, ρ.const u (neutral n)]
  obtain ⟨C, f⟩ := f
  refine ⟨lub X, b, fun F k h z p => dense.induction_on (p := fun z : Z.ker => F (A z)) ⟨z, p⟩ ((F.closed _).preimage (by fun_prop))
    (parts _ F k (fun _ => on _) h), ⟨C, fun u => ?_⟩, fun l => ?_⟩
  · refine bdl_and_height_le_of_tendsto (((ρ u).tendsto_iff (.of_forall xs) b).2 (tendsto_lub X)) tendsto_const_nhds (.of_forall fun s => ?_)
    have bdl n (_ : n ∈ s) : Bdl (ρ u (X n)) := e u n ▸ Bdl.inf (f _).1 (neutral n).1
    rw [(ρ u).map_finsetSup fun n _ => x n, ← m.exp]
    refine ⟨Bdl.finsetSup bdl, (ht_finsetSup_le bdl).trans (le_trans ?_ (mul_le_of_le_one_left ((ht_nonneg (f _).1).trans (f _).2) (sum s)))⟩
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun n _ => ?_
    rw [e, (ind _ n).ht_inf (f _).1 (neutral n).1, (neutral n).2, mul_zero, add_zero]
    exact mul_le_mul_of_nonneg_left ((f _).2.trans_eq (by simp [Flow.exp, Z.mem_ker.1 (g n).2])) (rk_nonneg _)
  · obtain ⟨C, p, l⟩ := (lipschitz_iff cont).1 l
    have lip (s : Finset ℕ) : Lip θ' ((∑ n ∈ s, rk (Q n)) * C) fun u => ρ u (s.sup X) := by
      induction s using Finset.cons_induction with
      | empty => simpa using .const ⊥
      | cons n s _ ih =>
        simp only [Finset.sum_cons, Finset.sup_cons, add_mul, (ρ _).map_sup (x n) (xs s)]
        exact .sup (by simpa only [e] using (l.moved c.1 m (g n).2).inf (fun _ => (f _).1) (neutral n).1 fun _ => (ind ..).symm) ih
          (code _ (x n)) (code _ (xs s))
    refine (lipschitz_iff (ρ.continuous b)).2 ⟨C, p, .of_near fun ε e => ?_⟩
    obtain ⟨s, d⟩ := (Metric.tendsto_nhds.1 (tendsto_lub X) ε e).exists
    exact ⟨_, (lip s).mono (mul_le_of_le_one_left p.le (sum s)), fun u => by rw [(ρ u).dist_eq b (xs s), dist_comm]; exact d.le⟩

def push (θ : Classes D Z) (q : Z.Hom Z') : Classes D Z' :=
  { θ with cls x := q (θ.cls x), measurable := (map_continuous q).measurable.comp θ.measurable, pos_cls := by simp [θ.pos_cls] }

theorem isCode_push {A : Z' → L.Sub ι} (q : Z.Hom Z') (c : θ.IsCode fun z => A (q z)) (u : UniformContinuous A) : (push θ q).IsCode A :=
  ⟨u, by simpa only [SubspaceFamilyCondition, q.surjective.forall, q.exp_map] using c.cheap, by simpa [Classes.Crosses, q.surjective.forall, push] using c.crosses⟩

theorem lipschitz_push {A : Z' → L.Sub ι} (q : Z.Hom Z') (l : θ.Lipschitz fun z => A (q z)) : (push θ q).Lipschitz A := by
  simpa [Classes.Lipschitz, q.surjective.forall, push] using l

theorem reducedFamilies [PrimeNumbers] [CodesHaveTestExtension] : ReducedFamilies := by
  refine ⟨fun {L} _ _ _ D Z θ A c f ⟨_, high⟩ => ?_⟩
  obtain ⟨Z', i, ρ, θ', inj, range, gen, m, code⟩ := exists_symmetries c
  obtain ⟨B, b, parts, height, lip⟩ := exists_generator c f m ρ gen (code _)
  have k := constants_le_fieldOf A
  have split z : ∃ g t, Z.pos g = 0 ∧ z = g * i (Z'.real t) := ⟨z * (i (Z'.real (Z.pos z)))⁻¹, Z.pos z, by simp [m.pos]⟩
  let N := (stabiliser A).comap (i : Z' →* Z)
  have fix u (h : u ∈ N) {X : L.Sub Unit} (x : fieldOf A X) : ρ u X = X :=
    fieldOf_ext (ρ u) ((SitedFieldEmbedding.id L).toPartialFieldEmb ⊤) le_rfl le_top (ρ.const u) (fun z => (gen u z).trans (h z)) x
  have mem u (h : ρ u B = B) : u ∈ N := fun z => by
    obtain ⟨g, t, p, rfl⟩ := split z
    have e : ρ u (A g) = A g :=
      (parts (agree (ρ u) ((SitedFieldEmbedding.id L).toPartialFieldEmb ⊤)) (fun _ _ _ n => ⟨⟨k n, trivial⟩, ρ.const u n⟩) ⟨⟨b, trivial⟩, h⟩ g p).2
    refine (gen u _).symm.trans ?_
    rw [← gen, ρ.apply_apply _ _ (fieldOf_self A g), Z'.real_comm, ρ.mul_apply _ _ (fieldOf_self A g), e]
  have : N.Normal := ⟨fun u h g => mem _ (by rw [ρ.mul_apply _ _ b, ρ.mul_apply _ _ b, fix u h (ρ.mem g b)]; simp [b])⟩
  have closed : IsClosed (N : Set Z') := by
    convert isClosed_eq (ρ.continuous b) (continuous_const (y := B)) using 1; exact Set.ext fun u => ⟨fun h => fix u h b, mem u⟩
  have le : N ≤ Z'.ker := fun u h => (m.pos u).symm.trans (stabiliser_le f high h)
  let q := Z'.toQuotient N closed le
  have eq u u' : q u = q u' ↔ ρ u B = ρ u' B := by
    rw [← mul_inv_eq_one, ← map_inv, ← map_mul, Flow.toQuotient_eq_one]
    exact ⟨fun h => by simpa [b] using congrArg (ρ u' ·) (fix _ h b), fun h => mem _ (by rw [ρ.mul_apply _ _ b, h]; simp [b])⟩
  obtain ⟨A', e⟩ : ∃ A' : _ → L.Sub Unit, ∀ u, A' (q u) = ρ u B := ⟨fun z => ρ (surjInv q.surjective z) B, fun u => (eq ..).1 (surjInv_eq ..)⟩
  have gen' u : ∀ z, ρ u (A' z) = A' (z * q u) := q.surjective.forall.2 fun z => by rw [← map_mul, e, e, ρ.mul_apply _ _ b]
  have field : fieldOf A' = fieldOf A := by
    refine le_antisymm (fieldOf_le.2 ⟨k, q.surjective.forall.2 fun u => e u ▸ ρ.mem u b⟩) (fieldOf_le.2 ⟨constants_le_fieldOf _, fun z => ?_⟩)
    obtain ⟨g, t, p, rfl⟩ := split z
    exact gen .. ▸ (parts (into (ρ (Z'.real t)) (fieldOf A')) (fun _ _ _ n => ⟨k n, by simpa only [ρ.const _ n] using constants_le_fieldOf A' n⟩)
      ⟨b, by simp [← e]⟩ g p).2
  have cont : UniformContinuous A' := Metric.uniformContinuous_iff.2 fun ε p => by
    obtain ⟨δ, d, H⟩ := Metric.uniformContinuous_iff.1 (ρ.uniformContinuous b) ε p
    refine ⟨δ, d, fun z z' l => ?_⟩
    obtain ⟨u, rfl⟩ := q.surjective z
    obtain ⟨u', rfl, h⟩ := Flow.exists_lift u z'
    rw [e, e]; exact H (h.trans_lt l)
  have sym : symmetries A' = .univ := Set.eq_univ_of_forall <| q.surjective.forall.2 fun u => ⟨(ρ u).restrict field.le, fun _ _ _ => ρ.const u, gen' u⟩
  have code := code _ B b
  simp only [← e] at code height lip eq
  obtain ⟨L', _, φ, keeps, swaps, all⟩ := CodesHaveTestExtension.out L
  obtain ⟨b, rich, sym, l⟩ := all _ (isCode_push q code cont)
    (by simpa only [FiniteHeight, q.surjective.forall, q.exp_map] using height) sym
  exact ⟨Z', _, i, q, ρ, A', inj, m.pos, range, fun _ => Flow.toQuotient_eq_one, gen, gen', field, q.surjective.forall₂.2 fun _ _ => (eq ..).2,
    L', _, φ, b, rich, sym, keeps, swaps, fun h => l (lipschitz_push q (lip h))⟩

end GaussianFoundations.Integers.Symmetry
end
end

-- CodesAndCurves/UnscaledDerivation.lean
section
noncomputable section
namespace GaussianFoundations.Probe
open Filter Topology Lin.Sub RiemannRochFamily
variable {Z : Flow} {b : Bounds Z} {F G H : Family Z} {k : ℝ}

structure Shadow (F G : Family Z) (P : Class G.L) (k : ℝ) where
  K : Lin
  [world : World K]
  φ : Ext F.L K
  ψ : Emb G.L K
  keeps : φ.Keeps
  swaps : (Neutral : Class F.L).HasSwaps → (Neutral : Class K).HasSwaps
  equivariant : Equivariant ψ
  ht_le {ι : Type} [Finite ι] {X : G.L.Sub ι} : Bdl X → Bdl (ψ X) ∧ ht (ψ X) ≤ k * ht X
  covers {ι : Type} [Finite ι] {X : F.L.Sub ι} : Neutral X → P.image ψ.toHom (φ X)
  twin : Twin ψ P G.A fun z => φ (F.A z)

instance fgx1035_1 : FoundationFieldType (@Shadow.world) := @Shadow.world

namespace Shadow

def refl (F : Family Z) : Shadow F F Neutral 1 :=
  ⟨F.L, .id _, .id _, fun _ _ _ _ _ _ _ _ _ h => h, id, fun _ _ => rfl, by simp, fun h => ⟨_, h, rfl⟩, fun _ _ _ _ _ => rfl⟩

def neutral {P} (s : Shadow F G P k) (hF : Rich b Neutral F.A) (hG : Rich b P G.A) (r : Roomy P) (l : P ≤ Neutral) : Shadow F G Neutral k :=
  { s with
    covers h := (s.covers h).imp fun _ h => ⟨l h.1, h.2⟩
    twin := s.twin.neutral s.equivariant (fun h => neutral_iff_le.2 (by simpa [h.2] using s.ht_le h.1)) r hG (hF.map s.φ fun _ => s.covers) }

theorem limit {𝒰} {G : ℕ → Family Z} {ξ : ℕ → ℝ} (Λ : ModelUltralimit 𝒰 (fun n => (G n).L) (fun n => (ξ n).exp) H.L)
    (t : ∀ z, Λ.To (fun n => (G n).A (z * Z.real (ξ n))) (H.A z)) (s : ∀ n, Shadow F (G n) Neutral k) (sym : ∀ n, Symmetric Neutral (G n).A)
    (k0 : 0 ≤ k) (lim : Tendsto (fun n => k * (ξ n).exp) 𝒰 (𝓝 0)) : Nonempty (Shadow F H Λ.Strict 0) := by
  obtain ⟨K, _, ⟨Λ'⟩⟩ := HasLimits.out 𝒰 (fun n => (s n).K) (fun _ => 1) Λ.le_atTop fun _ => one_pos
  obtain ⟨φ, keeps, hφ⟩ := exists_ext_limit Λ' (fun n => (s n).φ) fun n => (s n).keeps
  obtain ⟨ψ, hψ⟩ := exists_emb_limit Λ' Λ (fun n => (s n).ψ) k0 (fun n => (s n).ht_le) lim
  refine ⟨K, φ, ψ, keeps, fun h => Λ'.hasSwaps_neutral fun n => (s n).swaps h, fun g Y => ?_, fun _ => ⟨(hψ _).1.1, by simp [(hψ _).1.2]⟩,
    fun {ι _ Y} h => ?_, fun m g z Y ⟨X, x, n⟩ => ?_⟩
  · obtain ⟨X, x⟩ := Λ.exists_to Y
    exact ((hψ _).2 (Λ.to_perm g x)).unique (by simpa only [(s _).equivariant _] using Λ'.to_perm g ((hψ _).2 x))
  · choose X n e using fun n => (s n).covers h
    obtain ⟨X', x⟩ := Λ.exists_lim (X := X) (.of_ht_le (C := 0) (.of_forall fun i => ⟨(n i).1, by simp [(n i).2]⟩))
    exact ⟨X', ⟨X, x, n⟩, (((hψ _).2 x).congr (.of_forall e)).unique (hφ Y)⟩
  · exact tendsto_nhds_unique (Symmetric.tendsto_rk Λ' (A := fun n z => (s n).φ (F.A z)) (fun z => hφ _) g z ((hψ _).2 x))
      ((Symmetric.tendsto_rk Λ (A := fun n z => (G n).A (z * Z.real (ξ n))) t g z x).congr fun i =>
        (sym i _ m g z _ (n i)).trans ((s i).twin m g z _ (n i)).symm)

theorem neutral_apply {P} (s : Shadow F G P 0) {ι : Type} [Finite ι] (X : G.L.Sub ι) : Neutral (s.ψ X) :=
  isBundle_induction ((closed_neutral _).preimage s.ψ.continuous) (fun X h => neutral_iff_le.2 (by simpa using s.ht_le h)) X

theorem extension (s : Shadow F G Neutral 0) (φ : Ext G.L H.L) (nat : φ.Natural) (e : ∀ z, φ (G.A z) = H.A z) :
    Nonempty (Shadow F H (Neutral.image φ.toHom) 0) := by
  obtain ⟨K, _, χ, ψ, keeps, swaps, ⟨eq, n⟩, comm⟩ := nat s.K s.ψ ⟨s.equivariant, s.neutral_apply⟩
  refine ⟨K, χ.comp s.φ, ψ, keeps.comp s.keeps, swaps ∘ s.swaps, eq, fun _ => ⟨(n _).1, by simp [(n _).2]⟩, fun h => ?_, ?_⟩
  · obtain ⟨X, p, e⟩ := s.covers h
    exact ⟨_, ⟨X, p, rfl⟩, (comm X).trans (χ.eq_iff.2 e)⟩
  · rintro m g z _ ⟨X, p, rfl⟩
    rw [comm, ← funext e]
    exact (rk_members_map χ.toEmb χ.map_perm ..).trans ((s.twin m g z X p).trans (rk_members_map φ.toEmb φ.map_perm ..).symm)

theorem derived (s : Shadow F G Neutral 0) (hF : Rich b Neutral F.A) (hG : Rich b Neutral G.A) (sym : Symmetric Neutral G.A) (d : G.Derived H) :
    Nonempty (Shadow F H Neutral 0) := by
  induction d with
  | refl => exact ⟨s⟩
  | limit G H ξ Λ d t ih =>
    exact (limit Λ t (fun n => (ih n).some) (fun n => sym.derived hG (d n)) le_rfl (by simp)).map fun s =>
      s.neutral hF (.limit Λ (fun n => hG.derived (d n)) (fun _ => rfl) t) (roomy_constants Λ.constants) Λ.strict_le
  | extension G H φ d c e ih =>
    exact (ih.some.extension φ c.natural e).map fun s => s.neutral hF (funext e ▸ (hG.derived d).map φ fun X n => ⟨X, n, rfl⟩)
      (roomy_neutral.image (ψ := φ.toEmb) φ.map_perm φ.neutral_iff.2) fun _ _ _ ⟨_, n, e⟩ => e ▸ φ.neutral_iff.2 n

theorem exists_solution [RiemannRoch] (h : Rich b Neutral F.A) (sym : Symmetric Neutral F.A) (inj : F.A.Injective) :
    ∃ (G : Family Z) (H : G.Solution), F.Derived G ∧ Nonempty (Shadow F H.toFamily H.Λ.Strict 0) := by
  obtain ⟨L, _, ⟨Λ⟩⟩ := HasLimits.out (hyperfilter ℕ) (fun _ => F.L) (fun n => Real.exp (-n)) Nat.hyperfilter_le_atTop fun _ => Real.exp_pos _
  obtain ⟨A, t, f⟩ := b.exists_limit Λ (A := fun n z => F.A (z * Z.real (-n))) (C := fun _ => b.height)
    (fun n => by simpa using h.translate (Z.real (-n))) tendsto_const_nhds
  let G : Family Z := ⟨L, A⟩
  have d : F.Derived G := .limit (fun _ => F) G _ Λ (fun _ => .refl) t
  obtain ⟨s⟩ := limit (H := G) (G := fun _ => F) Λ t (fun _ => refl F) (fun _ => sym) zero_le_one (by
    simpa [Function.comp_def] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).mono_left Λ.le_atTop)
  have s := s.neutral h (.limit Λ (fun _ => h) (fun _ => rfl) t) (roomy_constants Λ.constants) Λ.strict_le
  have sym := sym.derived h d
  obtain ⟨H⟩ := RiemannRoch.out G (sym.linear (h.derived d) (h.injective f inj))
  exact ⟨G, H, d, limit H.Λ H.to_A (fun n => (s.derived h (h.derived d) sym (H.derived_term n)).some)
    (fun n => sym.derived (h.derived d) (H.derived_term n)) le_rfl (by simp)⟩

end Shadow
end GaussianFoundations.Probe
end
end

-- CodesAndCurves/Symmetry/Main.lean
section
namespace GaussianFoundations.Integers.Symmetry

instance [PrimeNumbers] : CodeSymmetries := codeSymmetries
instance : CodesHaveTestExtension := codesHaveTestExtension_holds
instance [PrimeNumbers] : ReducedFamilies := reducedFamilies

end GaussianFoundations.Integers.Symmetry
end

-- Categories/RescaledCodes/FiniteOffsetTestObjects.lean
section
noncomputable section
namespace GaussianFoundations.Cat
open Filter Topology Probe
variable {Z : Flow} {L L' : Lin} [World L] [World L'] {S : Set Site} {A : Z → L.Sub Unit}

structure FiniteOffsetProbes (S : Set Site) (A : Z → L.Sub Unit) where
  depth : ℝ → ℝ
  depth_pos {ε} : 0 < ε → 0 < depth ε
  offsets : ℕ → Finset Z
  bounded (m) : ∀ σ ∈ offsets m, Z.pos σ ∈ Set.Icc (-1) 1
  part : (ℤ × ℕ) × Z → L.Div
  nonneg (q) : 0 ≤ part q
  inf : Pairwise fun q q' => part q ⊓ part q' = 0
  total (i) : ∑ σ ∈ offsets i.2, ddeg (part (i, σ)) = 1
  Y : ℤ × ℕ → Z → L.Sub Unit
  neutral (i z) : Neutral (Y i z)
  on (i z) : On S (Y i z)
  rk_eq (i z z') : rk (Y i z) = rk (A z')
  far : ∃ c > 0, ∀ i z z', c ≤ dist (A z) (Y i z')
  congruent {ε q} : 0 < ε → 0 < ddeg (part q) → ∀ z, distAt ((depth ε * Z.exp z) • part q) (A z) (Y q.1 (z * q.2)) ≤ ε + 1 / (q.1.2 + 1)

namespace FiniteOffsetProbes
variable (M : FiniteOffsetProbes S A)

theorem exists_divisors {ε : ℝ} (e : 0 < ε) : ∃ c > 0, ∃ (V : ℤ → L.Div) (m : ℕ) (σ : ℤ → Z), Pairwise (fun i j => V i ⊓ V j = 0) ∧
    ∀ i, 0 ≤ V i ∧ c ≤ ddeg (V i) ∧ ∀ z, distAt (Z.exp z • V i) (A z) (M.Y (i, m) (z * σ i)) ≤ ε := by
  obtain ⟨m, l⟩ := exists_nat_one_div_lt (half_pos e)
  have d := M.depth_pos (half_pos e)
  have ne : (M.offsets m).Nonempty := Finset.nonempty_of_sum_ne_zero ((M.total (0, m)).trans_ne one_ne_zero)
  choose σ _ heavy using fun i => Finset.exists_le_of_sum_le ne (f := fun _ => ((M.offsets m).card : ℝ)⁻¹)
    (le_trans (by simp [ne.card_ne_zero]) (M.total (i, m)).ge)
  refine ⟨M.depth (ε / 2) * ((M.offsets m).card : ℝ)⁻¹, by positivity, fun i => M.depth (ε / 2) • M.part ((i, m), σ i), m, σ,
    fun i j n => smul_inf_smul d.le d.le (M.inf (by simp [n])), fun i => ⟨smul_nonneg d.le (M.nonneg _), by simpa [d] using heavy i, fun z => ?_⟩⟩
  rw [smul_smul, mul_comm]
  exact (M.congruent (half_pos e) (lt_of_lt_of_le (by positivity) (heavy i)) z).trans (by linarith)

include M

theorem congruences : Congruences S A := fun _ e =>
  have ⟨c, p, V, m, σ, d, h⟩ := M.exists_divisors e
  ⟨c, p, fun _ => ⟨(V ·.1), fun i z => M.Y (i.1, m) (z * σ i.1), fun i j n => d (by simpa [Fin.val_inj]),
    fun _ => ⟨(h _).1, (h _).2.1, fun z => ⟨M.neutral .., M.on .., M.rk_eq .., (h _).2.2 z⟩⟩⟩⟩

theorem le_ht : ∃ a > 0, ∀ z X, Bdl X → dist X (A z) < a → a * Z.exp z ≤ ht X := by
  obtain ⟨a, a0, far⟩ := M.far
  obtain ⟨c, c0, V, m, σ, -, h⟩ := M.exists_divisors (ε := a / 4) (by positivity)
  obtain ⟨p, l, h⟩ := h 0
  refine ⟨min (a / 4) (c * a / 8), by positivity, fun z X b d => ?_⟩
  have z0 := Z.exp_pos z
  have v := smul_nonneg z0.le p
  have n := M.neutral (0, m) (z * σ 0)
  have far := (far (0, m) z (z * σ 0)).trans (dist_triangle_left _ _ X)
  have low := loss_le v b n.1
  grw [loss, n.2, lenDist_triangle v X (A z), lenDist_le v X, lenDist, h z] at low
  · have : Z.exp z * c ≤ ddeg (Z.exp z • V 0) := by simpa [z0]
    grw [min_le_right]; nlinarith [divisor_degree_nonneg v, d.trans_le (min_le_left ..)]
  · exact divisor_degree_nonneg v

theorem linear (s : S.Countable) (o : ∀ z, On S (A z)) (b : ∀ z, Bdl (A z)) (u : UniformContinuous A) (h : ∃ C, ∀ z, ht (A z) ≤ C * Z.exp z) :
    RiemannRochFamily.Family.Linear ⟨L, A⟩ := by
  have r z := (M.rk_eq 0 1 z).symm.trans (M.rk_eq 0 1 1)
  have r1 : rk (A 1) < 1 := not_le.1 fun l => by
    obtain ⟨a, p, H⟩ := M.le_ht
    exact p.not_ge (by simpa using H 1 ⊤ Bdl.top (by rwa [eq_of_le_of_rk_le (a := A 1) le_top (by simpa), dist_self]))
  refine ⟨b, r, u, h, M.le_ht, S, s, o, fun δ d => ?_⟩
  obtain ⟨C, -, H⟩ := M.congruences.exists_neutral o b h.choose_spec r r1 d
  exact ⟨C, fun s g z ξ R hg hξ hR hz => (H s g z ξ R hg hξ hR hz).imp fun _ h => ⟨h.1, h.2.2⟩⟩

def bounds (b : Shape Z) (C : ℝ) : Bounds Z := ⟨b, C, _, Z.isCompact_setOf_pos_mem_Icc (-1) 1, M.depth, M.depth_pos⟩

theorem rich {b : Shape Z} {C} (f : b.Fits C A) (f' : ∀ i, b.Fits 0 (M.Y i)) {𝒰} {ξ : ℕ → ℝ} (Λ : ModelUltralimit 𝒰 (fun _ => L) (fun n => (ξ n).exp) L')
    {A' : Z → L'.Sub Unit} (t : ∀ z, Λ.To (fun n => A (z * Z.real (ξ n))) (A' z)) : Rich (M.bounds b C) Λ.constants.toClass A' := by
  let J i : Window L (M.bounds b C).offsets := .finite (M.offsets i.2) (σ := id) (fun σ => M.nonneg (i, σ)) (fun _ _ n => M.inf (by simpa))
    (M.bounded _) (M.total i)
  choose p hY hJ using fun x : ℝ => Probe.exists_limit Λ (b := M.bounds b C) (A := fun n z => A (z * Z.real (ξ n))) t
    (Y := fun n z => M.Y (⌊x * n⌋, n) (z * Z.real (ξ n))) (fun n => by simpa using! (f' _).translate₀ _) tendsto_const_nhds
    (fun n => J (⌊x * n⌋, n)) fun ε e z η l => by
      filter_upwards [Λ.le_atTop (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const (sub_pos.2 l))] with n (l : _ ≤ _)
      have d := (mul_pos (M.depth_pos e) (Z.exp_pos (z * Z.real (ξ n)))).le
      rw [mul_assoc, ← Z.exp_real, ← Z.exp_mul]
      refine Window.finite_crosses _ _ _ _ _ d ((Finset.sum_le_sum fun σ _ => ?_).trans
        ((Finset.sum_mul ..).symm.trans ((congrArg (· * _) (M.total (⌊x * n⌋, n))).trans (one_mul _))).le)
      rw [lenDist, map_smul, smul_eq_mul, mul_comm _ (ddeg _), mul_assoc (ddeg _)]
      obtain h | h := (divisor_degree_nonneg (M.nonneg ((⌊x * n⌋, n), σ))).eq_or_lt
      · simp [← h]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ d) h.le
      simpa only [id, mul_assoc, Z.real_comm] using (M.congruent e h (z * Z.real (ξ n))).trans (le_sub_iff_add_le'.1 l)
  refine ⟨b.fits_limit Λ (A := fun n z => A (z * Z.real (ξ n))) (fun n => by simpa using! f.translate (Z.real (ξ n))) t, p,
    fun x z => ⟨_, hY x z, fun _ => M.neutral ..⟩, Window.separate_limit Λ hJ fun x y e => ?_⟩
  filter_upwards [Λ.le_atTop ((tendsto_natCast_atTop_atTop.const_mul_atTop (abs_sub_pos.2 e)).eventually_ge_atTop 1)] with n (l : _ ≤ _)
  have e i : (J i).part .univ = _ := Window.finite_univ ..
  rw [e, e, sum_inf_sum (fun _ => M.nonneg _) (fun _ => M.nonneg _) fun _ _ _ _ => M.inf fun e => l.not_gt ?_, map_zero]
  simpa [← sub_mul] using Int.abs_sub_lt_one_of_floor_eq_floor (congrArg (·.1.1) e)

end FiniteOffsetProbes
end GaussianFoundations.Cat
end
end

-- Categories/RescaledCodes/PrimeIntervals.lean
section
noncomputable section
namespace GaussianFoundations.Cat
open Filter Topology Function Bridge
variable {Z : Flow} (π : AnyPrimes Z) {P Q : Type}

structure Scattered (V : Q → ℕ → DivisorGroup P) : Prop where
  nonneg (q n) : 0 ≤ V q n
  le_one (q n) : dd (V q n) ≤ 1
  once {q n q' n' p} : 0 < (V q n).1 p → 0 < (V q' n').1 p → q = q' ∧ n = n'

theorem exists_windows (I : Type) [Countable I] : ∃ a > 0, ∃ (t : I → ℝ) (s : I → Finset π.P), Tendsto t cofinite atTop ∧ Pairwise (Disjoint on s) ∧
    ∀ i, (∀ p ∈ s i, |Z.pos (π.cls p) - t i| ≤ 1) ∧ a ≤ ∑ p ∈ s i, Z.pos (π.cls p) / Z.exp (π.cls p) := by
  obtain ⟨a, a0, h⟩ := π.mertens
  obtain ⟨f, inj⟩ := exists_injective_nat I
  choose next le s h using frequently_atTop.1 h
  let T (n : ℕ) : ℝ := n.rec 0 fun _ T => next T + 3
  have low (n : ℕ) : n ≤ T n := n.rec (by simp [T]) fun n l => show _ ≤ next (T n) + 3 by push_cast; linarith [le (T n)]
  have mono : Monotone T := monotone_nat_of_le_succ fun n => show _ ≤ next (T n) + 3 by linarith [le (T n)]
  refine ⟨a, a0, fun i => next (T (f i)), fun i => s (T (f i)), tendsto_atTop_mono (fun _ => (low _).trans (le _))
    (tendsto_natCast_atTop_atTop.comp (Nat.cofinite_eq_atTop ▸ inj.tendsto_cofinite)), ?_, fun _ => h _⟩
  refine ((pairwise_disjoint_on (s ∘ T)).2 fun m n l => Finset.disjoint_left.2 fun p hm hn => ?_).comp_of_injective inj
  linarith [(abs_le.1 ((h _).1 p hm)).2, (abs_le.1 ((h _).1 p hn)).1, le (T n), show next (T m) + 3 ≤ _ from mono l]

theorem exists_scattered {r : ℕ → ℝ} (r0 : ∀ m, 0 < r m) : ∃ a > 0, ∃ (N : ℕ → Finset Z) (t : ℤ × ℕ → ℕ → ℝ) (V : (ℤ × ℕ) × Z → ℕ → DivisorGroup π.P),
    Scattered V ∧ (∀ m, ∀ σ ∈ N m, Z.pos σ ∈ Set.Icc (-1) 1) ∧ (∀ i, Tendsto (t i) (hyperfilter ℕ) atTop) ∧ (∀ i n, ∑ σ ∈ N i.2, dd (V (i, σ) n) = 1) ∧
      ∀ q n p, 0 < (V q n).1 p → a * (V q n).1 p ≤ Z.pos (π.cls p) / Z.exp (π.cls p) ∧ dist ((π.cls p)⁻¹ * Z.real (t q.1 n)) q.2 < r q.1.2 := by
  classical
  obtain ⟨a, a0, t, s, far, apart, h⟩ := exists_windows π ((ℤ × ℕ) × ℕ)
  choose near heavy using h
  choose c N cell using fun m => Probe.exists_cells (Z.isCompact_setOf_pos_mem_Icc (-1) 1) (r0 m)
  have cell k p (m : p ∈ s k) := cell k.1.2 ((π.cls p)⁻¹ * Z.real (t k)) (by simpa [Z.pos_mul, Z.pos_real, and_comm, add_comm] using abs_le.1 (near k p m))
  let w p := Z.pos (π.cls p) / Z.exp (π.cls p)
  have w0 p : 0 < w p := div_pos (π.pos_pos p) (Z.exp_pos _)
  have T0 k : 0 < ∑ p ∈ s k, w p := a0.trans_le (heavy k)
  let part (q : (ℤ × ℕ) × Z) n := {p ∈ s (q.1, n) | c q.1.2 ((π.cls p)⁻¹ * Z.real (t (q.1, n))) = q.2}
  let V q n : DivisorGroup π.P := ⟨Set.indicator (part q n) fun p => w p / ∑ p ∈ s (q.1, n), w p, (part q n).finite_toSet.subset Set.support_indicator_subset⟩
  have deg q n : dd (V q n) = ∑ p ∈ part q n, w p / ∑ p ∈ s (q.1, n), w p := (finsum_mem_def ..).symm.trans (finsum_mem_coe_finset ..)
  have total k : ∑ p ∈ s k, w p / ∑ p ∈ s k, w p = 1 := by rw [← Finset.sum_div, div_self (T0 k).ne']
  have val q n p : (V q n).1 p = Set.indicator (part q n) (fun p => w p / ∑ p ∈ s (q.1, n), w p) p := rfl
  have mem {q n} {p : π.P} (h : 0 < (V q n).1 p) := Finset.mem_filter.1 (Set.mem_of_indicator_ne_zero (val q n p ▸ h).ne')
  refine ⟨a, a0, fun m => {σ ∈ N m | Z.pos σ ∈ Set.Icc (-1) 1}, fun i n => t (i, n), V,
    ⟨fun q n => Set.indicator_nonneg fun p _ => (div_pos (w0 p) (T0 _)).le, fun q n => ?_, fun {q n q' n' p} h h' => ?_⟩, by simp +contextual,
    fun i => (far.comp (Prod.mk_right_injective i).tendsto_cofinite).mono_left hyperfilter_le_cofinite, fun i n => ?_, fun q n p h => ⟨?_, ?_⟩⟩
  · rw [deg, ← total (q.1, n)]; exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) fun p _ _ => (div_pos (w0 p) (T0 _)).le
  · obtain ⟨e, rfl⟩ := Prod.mk_inj.1 (apart.eq (Finset.not_disjoint_iff.2 ⟨p, (mem h).1, (mem h').1⟩))
    exact ⟨Prod.ext e (by rw [← (mem h).2, ← (mem h').2, e]), rfl⟩
  · simp only [deg]
    exact (Finset.sum_fiberwise_of_maps_to (fun p m => Finset.mem_filter.2 ⟨(cell _ p m).1, (cell _ p m).2.1⟩) _).trans (total (i, n))
  · rw [val, Set.indicator_of_mem (Finset.mem_filter.2 (mem h) : p ∈ part q n), mul_div, div_le_iff₀' (T0 _)]
    exact mul_le_mul_of_nonneg_right (heavy _) (w0 p).le
  · exact (mem h).2 ▸ (cell _ p (mem h).1).2.2

end GaussianFoundations.Cat
end
end

-- Categories/Subobjects.lean
section
noncomputable section
namespace GaussianFoundations.Cat
open CategoryTheory Limits MonoidalCategory Functor.LaxMonoidal Function Statement Bridge
variable {D : Type} [SmallCategory D] [Abelian D] {A B E F G : D} {X Y : Subobject E}

def elems (X : Subobject E) : AddSubgroup (FreydMitchellElements E) := (el X.arrow).range

theorem mem_ofSubobject_iff {x} : x ∈ auxiliaryTransform X ↔ x () ∈ elems X := by simp [shf_eq_im_arrow, mem_im, elems, funext_iff, Unique.forall_iff]

theorem le_iff_elems : X ≤ Y ↔ ∀ a ∈ elems X, a ∈ elems Y := by
  rw [← auxiliaryTransform.le_iff_le]
  exact ⟨fun h a m => mem_ofSubobject_iff.1 (h ((mem_ofSubobject_iff (x := fun _ => a)).2 m)), fun h x m => mem_ofSubobject_iff.2 (h _ (mem_ofSubobject_iff.1 m))⟩

theorem ext_elems (h : ∀ a, a ∈ elems X ↔ a ∈ elems Y) : X = Y := le_antisymm (le_iff_elems.2 (h · |>.1)) (le_iff_elems.2 (h · |>.2))

theorem ofSubobject_inf (X Y : Subobject E) : auxiliaryTransform (X ⊓ Y) = auxiliaryTransform X ⊓ auxiliaryTransform Y := auxiliaryTransform.map_inf X Y
theorem ofSubobject_sup (X Y : Subobject E) : auxiliaryTransform (X ⊔ Y) = auxiliaryTransform X ⊔ auxiliaryTransform Y := auxiliaryTransform.map_sup X Y
theorem ofSubobject_imageSubobject (f : A ⟶ E) : auxiliaryTransform (imageSubobject f) = im fun _ => f := im_image f

@[simp] theorem mem_image {f : A ⟶ E} {b} : b ∈ elems (imageSubobject f) ↔ ∃ a, el f a = b := by
  rw [← mem_ofSubobject_iff (x := fun _ => b), ofSubobject_imageSubobject]; simp [mem_im, funext_iff]

@[simp] theorem mem_img {f : E ⟶ F} {b} : b ∈ elems (subobjectImage f X) ↔ ∃ a ∈ elems X, el f a = b := by rw [subobjectImage, mem_image]; simp [elems]
@[simp] theorem mem_top {a} : a ∈ elems (⊤ : Subobject E) := by rw [← mem_ofSubobject_iff (x := fun _ => a)]; simp
@[simp] theorem mem_bot {a} : a ∈ elems (⊥ : Subobject E) ↔ a = 0 := by rw [← mem_ofSubobject_iff (x := fun _ => a)]; simp [funext_iff]
@[simp] theorem mem_inf {a} : a ∈ elems (X ⊓ Y) ↔ a ∈ elems X ∧ a ∈ elems Y := by rw [← mem_ofSubobject_iff (x := fun _ => a), ofSubobject_inf]; simp [mem_ofSubobject_iff]

@[simp] theorem mem_preimg {f : A ⟶ E} {a} : a ∈ elems (preimg f X) ↔ el f a ∈ elems X := by
  obtain ⟨π, p⟩ : ∃ π, IsPullback π (preimg f X).arrow X.arrow f := ⟨_, Subobject.isPullback f X⟩
  refine ⟨by rintro ⟨x, rfl⟩; exact ⟨el π x, by simp only [← elementMap_comp₂]; exact congrArg (el · x) p.w⟩, fun m => ?_⟩
  obtain ⟨K, k, -, h⟩ := exists_preimage (fun _ : Unit => f) fun _ => X.arrow
  obtain ⟨x, rfl⟩ := (h a).1 (m.imp fun _ e => funext fun _ => e)
  obtain ⟨u, e⟩ := exists_lift (g := fun _ => k ≫ f) (ev_unit_inj X.arrow) (im_le.2 fun y => by rw [ev_comp]; exact (h _).2 ⟨y, rfl⟩)
  exact ⟨el (p.lift u k (congrFun e ())) x, by rw [← elementMap_comp₂]; exact congrArg (el · x) (p.lift_snd ..)⟩

theorem exists_eq_image (X : Subobject E) : ∃ (A : D) (f : A ⟶ E), Mono f ∧ imageSubobject f = X :=
  ⟨_, X.arrow, inferInstance, ext_elems fun _ => mem_image⟩

theorem img_image (f : A ⟶ E) (g : E ⟶ F) : subobjectImage g (imageSubobject f) = imageSubobject (f ≫ g) := ext_elems (by simp)
theorem img_top (f : A ⟶ E) : subobjectImage f ⊤ = imageSubobject f := ext_elems (by simp)
theorem img_img (f : E ⟶ F) (g : F ⟶ G) (X) : subobjectImage g (subobjectImage f X) = subobjectImage (f ≫ g) X := ext_elems (by simp)
theorem preimg_preimg (f : E ⟶ F) (g : F ⟶ G) (X) : preimg f (preimg g X) = preimg (f ≫ g) X := ext_elems (by simp)
@[simp] theorem img_id (X : Subobject E) : subobjectImage (𝟙 E) X = X := ext_elems (by simp)
theorem img_le_iff {f : E ⟶ F} {Y} : subobjectImage f X ≤ Y ↔ X ≤ preimg f Y := by simp [le_iff_elems]
theorem subobjectImage_preimg (f : E ⟶ F) (Y) : subobjectImage f (preimg f Y) = subobjectImage f ⊤ ⊓ Y := ext_elems (by aesop)
theorem preimg_subobjectImage (f : E ⟶ F) [Mono f] (X) : preimg f (subobjectImage f X) = X := ext_elems (by simp [(el_injective₂ f).eq_iff])

theorem img_iso (e : E ≅ F) (X) : subobjectImage e.hom X = preimg e.inv X := by rw [← preimg_subobjectImage e.inv (subobjectImage _ _), img_img]; simp

theorem image_eq (u : B ⟶ A) [Epi u] {f : A ⟶ E} {g : B ⟶ E} (h : g = u ≫ f) : imageSubobject g = imageSubobject f :=
  auxiliaryTransform.injective (by simpa only [ofSubobject_imageSubobject] using im_eq_im u fun _ => h)

theorem ofSubobject_img (f : E ⟶ F) (X) : auxiliaryTransform (subobjectImage f X) = push f (auxiliaryTransform X) := by rw [subobjectImage, ofSubobject_imageSubobject, shf_eq_im_arrow, push_im]

theorem cokernel_eq_zero {a} : el (cokernel.π X.arrow) a = 0 ↔ a ∈ elems X := elements_exact_of_exact (ShortComplex.exact_cokernel X.arrow) a

theorem isQuot_coe (X : Subobject E) : IsQuot ⊥ (auxiliaryTransform X) X := isQuot_im (ev_unit_inj _)

theorem isQuot_modulo (X Y : Subobject E) : IsQuot (auxiliaryTransform (X ⊓ Y)) (auxiliaryTransform X) (modulo X Y) :=
  ⟨auxiliaryTransform.monotone inf_le_left, _, _, factorThruImageSubobject (X.arrow ≫ cokernel.π Y.arrow), ev_unit_inj X.arrow, rfl,
    inferInstanceAs (Epi (factorThruImageSubobject _)), fun a => (el_eq_zero_iff (imageSubobject (X.arrow ≫ cokernel.π Y.arrow)).arrow).symm.trans <| by
      rw [mem_ofSubobject_iff, mem_inf]
      refine .trans ?_ (and_iff_right ⟨a, rfl⟩).symm
      rw [← cokernel_eq_zero, ev_apply, ← elementMap_comp₂ X.arrow]
      exact Eq.congr_left ((elementMap_comp₂ ..).symm.trans (congrArg (el · a) (imageSubobject_arrow_comp _)))⟩

theorem map_preimg (Φ : D ⥤ D) [Φ.Additive] [PreservesFiniteLimits Φ] (f : A ⟶ E) (X : Subobject E) :
    imageSubobject (Φ.map (preimg f X).arrow) = preimg (Φ.map f) (imageSubobject (Φ.map X.arrow)) := by
  have key {E F : D} {X : Subobject E} {q : E ⟶ F} (h : ∀ a, el q a = 0 ↔ a ∈ elems X) b : (∃ a, el (Φ.map X.arrow) a = b) ↔ el (Φ.map q) b = 0 := by
    obtain ⟨_, e⟩ := shortComplex_exact_of_exact_el (f := X.arrow) (g := q) h
    exact (elements_exact_of_exact (e.map_of_mono_of_preservesKernel Φ (inferInstanceAs (Mono X.arrow)) inferInstance) b).symm
  refine ext_elems fun a => ?_
  rw [mem_preimg, mem_image, mem_image, key (X := X) fun _ => cokernel_eq_zero, key (q := f ≫ cokernel.π X.arrow) (by simp [cokernel_eq_zero])]; simp

variable [MonoidalCategory D] [SymmetricCategory D] [Numbers D] [Statement.Rules D]

theorem distance_eq (X Y : Subobject E) : distance X Y = (Bridge.size Statement.Numbers.rank) (auxiliaryTransform X ⊔ auxiliaryTransform Y) - (Bridge.size Statement.Numbers.rank) (auxiliaryTransform X ⊓ auxiliaryTransform Y) := by
  rw [← ofSubobject_sup, ← ofSubobject_inf, size_ofSubobject, size_ofSubobject, distance]

theorem rank_modulo (X Y : Subobject E) : rank (modulo X Y) = rank (X : D) - rank ((X ⊓ Y : Subobject E) : D) := by
  rw [(isQuot_modulo X Y).size rank, size_ofSubobject, size_ofSubobject]

theorem subbundle_iff : IsSubbundle X ↔ Sat (auxiliaryTransform X) ⊤ := (isQuot_ofSubobject_cokernel X).bundle_iff

variable {S : Type} [SmallCategory S] [MonoidalCategory S] (ι : S ⥤ D) [ι.Monoidal] {U V Q R : S}

theorem cylinder_imageSubobject (f : A ⟶ ι.obj U) (Q) : tensorSubobject ι (imageSubobject f) Q = imageSubobject (f ▷ _ ≫ μ ι U Q) :=
  (image_eq (factorThruImageSubobject f ▷ _) (by simp [← comp_whiskerRight_assoc])).symm

def beside (f : ι.obj U ⟶ ι.obj V) (Q : S) : ι.obj (U ⊗ Q) ⟶ ι.obj (V ⊗ Q) := Functor.OplaxMonoidal.δ ι U Q ≫ f ▷ _ ≫ μ ι V Q

@[simp] theorem beside_map (f : U ⟶ V) (Q) : beside ι (ι.map f) Q = ι.map (f ▷ Q) := by simp [beside]
@[simp] theorem whisker_map (f : U ⟶ V) (Q) : whisker ι Q (ι.map f) = ι.map (Q ◁ f) := by simp [whisker]

theorem cylinder_img (f : ι.obj U ⟶ ι.obj V) (X Q) : tensorSubobject ι (subobjectImage f X) Q = subobjectImage (beside ι f Q) (tensorSubobject ι X Q) := by
  rw [subobjectImage, cylinder_imageSubobject, tensorSubobject, img_image]; simp [beside]

theorem cylinder_preimageSubobject (b : IsBundle (ι.obj Q)) (f : ι.obj U ⟶ ι.obj V) (X) : tensorSubobject ι (preimg f X) Q = preimg (beside ι f Q) (tensorSubobject ι X Q) := by
  have := Rules.left_exact b
  have := preservesFiniteLimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight (ι.obj Q))
  have e (U) := img_iso (Functor.Monoidal.μIso ι U Q)
  simp only [Functor.Monoidal.μIso_hom, Functor.Monoidal.μIso_inv] at e
  have h : imageSubobject (_ ▷ ι.obj Q) = preimg (f ▷ _) (imageSubobject (_ ▷ _)) := map_preimg (tensorRight (ι.obj Q)) f X
  rw [tensorSubobject, tensorSubobject, ← img_image, ← img_image, e, e, h, preimg_preimg, preimg_preimg]; simp [beside]

@[simp] theorem tensorSubobject_top (Q) : tensorSubobject ι (⊤ : Subobject (ι.obj U)) Q = ⊤ := ext_elems fun a => by rw [tensorSubobject, mem_image]; simpa only [mem_top, iff_true] using elements_surjective_of_epi _ a

theorem img_associator_cylinder_cylinder (X : Subobject (ι.obj U)) (Q R) : subobjectImage (ι.map (α_ U Q R).hom) (tensorSubobject ι (tensorSubobject ι X Q) R) = tensorSubobject ι X (Q ⊗ R) := by
  rw [tensorSubobject.eq_1 ι X, cylinder_imageSubobject, img_image]
  refine image_eq ((α_ _ _ _).hom ≫ _ ◁ μ ι Q R) ?_
  simp [whisker_exchange_assoc]

theorem img_cylinder_of_iso (e : Q ≅ R) (X : Subobject (ι.obj U)) : subobjectImage (ι.map (U ◁ e.hom)) (tensorSubobject ι X Q) = tensorSubobject ι X R := by
  rw [tensorSubobject, img_image]; exact image_eq (_ ◁ ι.map e.hom) (by simp [whisker_exchange_assoc])

theorem ofSubobject_cylinder (X : Subobject (ι.obj U)) (Q) : auxiliaryTransform (tensorSubobject ι X Q) = push ((β_ _ _).hom ≫ μ ι U Q) (times ⊤ (auxiliaryTransform X)) := by
  rw [tensorSubobject, ofSubobject_imageSubobject, ← up, shf_eq_im_arrow, up_im, push_im]; exact (im_eq_im (β_ _ _).hom (by simp)).symm

@[simp] theorem tensorSubobject_bot (Q) : tensorSubobject ι (⊥ : Subobject (ι.obj U)) Q = ⊥ := auxiliaryTransform.injective (by rw [ofSubobject_cylinder]; simp [times])

variable {ι} {X Y : Subobject (ι.obj U)} (b : IsBundle (ι.obj Q))
include b

theorem tensorSubobject_inf (X Y : Subobject (ι.obj U)) : tensorSubobject ι (X ⊓ Y) Q = tensorSubobject ι X Q ⊓ tensorSubobject ι Y Q := by
  have := Rules.left_exact b
  have := preservesFiniteLimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight (ι.obj Q))
  obtain ⟨A, f, -, rfl⟩ := exists_eq_image X
  have h : imageSubobject (_ ▷ ι.obj Q) = preimg (f ▷ _) (imageSubobject (_ ▷ _)) := map_preimg (tensorRight (ι.obj Q)) f Y
  have e (X) : tensorSubobject ι (subobjectImage f X) Q = subobjectImage (f ▷ _ ≫ μ ι U Q) (imageSubobject (X.arrow ▷ _)) := by rw [subobjectImage, cylinder_imageSubobject, img_image]; simp
  rw [cylinder_imageSubobject, ← img_top, ← img_top, ← subobjectImage_preimg, ← subobjectImage_preimg, e, h, tensorSubobject, ← img_image, ← preimg_preimg, preimg_subobjectImage]

theorem isQuot_cylinder (b' : IsBundle (ι.obj U)) (h : IsQuot (auxiliaryTransform X) (auxiliaryTransform Y) E) : IsQuot (auxiliaryTransform (tensorSubobject ι X Q)) (auxiliaryTransform (tensorSubobject ι Y Q)) (ι.obj Q ⊗ E) := by
  rw [ofSubobject_cylinder, ofSubobject_cylinder]; exact ((isQuot_top _).times b b' h).push _

end GaussianFoundations.Cat
end
end

-- Categories/LimitCategory/TermInequalities.lean
section
noncomputable section
namespace GaussianFoundations.Cat.Build
open CategoryTheory Limits Statement Bridge Function
variable {C : Type} [SmallCategory C] [Abelian C] {E F G K : C} {X Y : Subobject E}

set_option maxHeartbeats 2400000 in
theorem isShortExact_iff {f : K ⟶ E} {g : E ⟶ F} : IsShortExact f g ↔ Mono f ∧ Epi g ∧ Exact (el f) (el g) :=
  ⟨fun ⟨_, h⟩ => ⟨h.mono_f, h.epi_g, elements_exact_of_exact h.exact⟩, fun ⟨m, e, h⟩ => (shortComplex_exact_of_exact_el h).imp fun _ h => .mk' h m e⟩

theorem isShortExact_arrow (X : Subobject E) : IsShortExact X.arrow (cokernel.π X.arrow) :=
  isShortExact_iff.2 ⟨inferInstance, inferInstance, fun _ => cokernel_eq_zero⟩

theorem exists_factor (k : K ⟶ E) [Mono k] (f : F ⟶ E) (h : ∀ a, ∃ b, el k b = el f a) : ∃ g, g ≫ k = f :=
  ⟨_, Abelian.monoLift_comp k f (elementMap_ext fun a => by obtain ⟨b, e⟩ := h a; rw [elementMap_comp₂, ← e, ← elementMap_comp₂]; simp)⟩

abbrev ker (f : E ⟶ F) := preimg f ⊥

abbrev sz (χ : C → ℝ) (X : Subobject E) := χ X

theorem img_eq_ker {f : K ⟶ E} {g : E ⟶ F} (h : Exact (el f) (el g)) : subobjectImage f ⊤ = ker g := ext_elems (by simp [h _])

theorem img_arrow (X : Subobject E) : subobjectImage X.arrow ⊤ = X := by rw [img_top]; exact ext_elems fun _ => mem_image

section
variable (χ : C → ℝ) [Bridge.Adds χ] (f : E ⟶ F)

@[simp] theorem sz_bot : sz χ (⊥ : Subobject E) = 0 := by simp [sz, (isQuot_coe _).size χ]
@[simp] theorem sz_top : sz χ (⊤ : Subobject E) = χ E := adds_iso χ (⊤ : Subobject E).arrow

theorem sz_modular (X Y : Subobject E) : sz χ (X ⊔ Y) + sz χ (X ⊓ Y) = sz χ X + sz χ Y := by
  simpa only [sz, (isQuot_coe _).size χ, size_bot, sub_zero, ofSubobject_sup, ofSubobject_inf] using size_modular χ (auxiliaryTransform X) (auxiliaryTransform Y)

theorem sz_add (Y) : sz χ (Y ⊓ ker f) + sz χ (subobjectImage f Y) = sz χ Y := by
  refine (adds χ (k := Subobject.ofLE _ Y inf_le_left) (q := factorThruImageSubobject (Y.arrow ≫ f)) fun a => ?_).symm
  have : el f (el Y.arrow a) = 0 ↔ el Y.arrow a ∈ elems (Y ⊓ ker f) := by simp [show el Y.arrow a ∈ elems Y from ⟨a, rfl⟩]
  rw [← el_eq_zero_iff (imageSubobject (Y.arrow ≫ f)).arrow, ← elementMap_comp₂, imageSubobject_arrow_comp, elementMap_comp₂, this]
  exact exists_congr fun b => by rw [← (el_injective₂ Y.arrow).eq_iff, ← elementMap_comp₂, Subobject.ofLE_arrow]

theorem sz_ker : sz χ (ker f) + sz χ (subobjectImage f ⊤) = χ E := by rw [← sz_top χ (E := E), ← sz_add χ f ⊤, top_inf_eq]

theorem sz_img [Mono f] (Y) : sz χ (subobjectImage f Y) = sz χ Y := by rw [← sz_add χ f Y, show ker f = ⊥ from ext_elems (by simp), inf_bot_eq, sz_bot, zero_add]

theorem sz_preimg (Z) : sz χ (preimg f Z) + sz χ (subobjectImage f ⊤ ⊔ Z) = χ E + sz χ Z := by
  have := sz_add χ f (preimg f Z)
  rw [subobjectImage_preimg, inf_of_le_right (le_iff_elems.2 (by simp +contextual))] at this
  linarith [sz_ker χ f, sz_modular χ (subobjectImage f ⊤) Z]

theorem sz_exact {k : K ⟶ E} {f : E ⟶ F} [Mono k] (h : Exact (el k) (el f)) : sz χ (ker f) = χ K := by rw [← img_eq_ker h, sz_img, sz_top]

end

variable [MonoidalCategory C] [SymmetricCategory C] [Numbers C] [Statement.Rules C] {v w : ℝ}

def chi (w : ℝ) (E : C) := degree E + w * rank E

instance : Bridge.Adds (chi (C := C) w) := ⟨fun h => by simp only [chi, Rules.rank_add h, Rules.degree_add h]; ring⟩

theorem rank_mono (l : X ≤ Y) : sz rank X ≤ sz rank Y := by simpa only [size_ofSubobject] using subobjectRank_mono (auxiliaryTransform.monotone l)

theorem rank_le (X : Subobject E) : sz rank X ≤ rank E := (rank_mono le_top).trans (sz_top _).le

theorem bundle_mono (b : IsBundle E) (k : K ⟶ E) [Mono k] : IsBundle K := bundle_of_inj b (ev_unit_inj k)

theorem bundle_ext (f : E ⟶ F) (g : E ⟶ G) (b : IsBundle F) (b' : IsBundle G) (h : ∀ a, el f a = 0 → el g a = 0 → a = 0) : IsBundle E := fun Y z => by
  have k {F} (f : E ⟶ F) (b : IsBundle F) := le_iff_elems.1 <| img_le_iff.1
    (b (subobjectImage f Y) (le_antisymm (by linarith [sz_add rank f Y, Rules.rank_nonneg (↑(Y ⊓ ker f) : C)]) (Rules.rank_nonneg _))).le
  exact le_bot_iff.1 (le_iff_elems.2 fun a m => mem_bot.2 (h a (by simpa using k f b a m) (by simpa using k g b' a m)))

theorem subbundle_ker (b : IsBundle F) (f : E ⟶ F) : IsSubbundle (ker f) := by
  obtain ⟨z, h⟩ := shortComplex_exact_of_exact_el (f := (ker f).arrow) (g := f) fun _ => mem_bot.symm.trans mem_preimg.symm
  have := h.mono_cokernelDesc
  exact bundle_mono b (cokernel.desc _ f z)

theorem saturate (l : X ≤ Y) (b : IsSubbundle Y) : ∃ Z, X ≤ Z ∧ Z ≤ Y ∧ IsSubbundle Z ∧ sz rank Z = sz rank X ∧ sz degree X ≤ sz degree Z := by
  obtain ⟨Z, a, r, s⟩ := auxiliaryTransform.surjective.exists.1 (exists_sat (auxiliaryTransform.monotone l))
  exact ⟨Z, auxiliaryTransform.le_iff_le.1 a, auxiliaryTransform.le_iff_le.1 s.le, subbundle_iff.2 (s.trans (subbundle_iff.1 b)), by simpa only [size_ofSubobject] using And.intro r (dgr_le_of_le_of_rnk_le a r.le)⟩

theorem h₁_eq_chi (b : IsBundle E) (w) : h₁ E w = h₀ E w - chi w E := by rw [h₁_eq b, chi]; ring

theorem le_h₀ (b : IsBundle E) (w) (Y : Subobject E) : sz (chi w) Y ≤ h₀ E w := (Rules.slopes_max w b).2 ⟨Y, rfl⟩

theorem exists_h₀ (b : IsBundle E) (w) : ∃ Y : Subobject E, sz (chi w) Y = h₀ E w := (Rules.slopes_max w b).1

theorem le_h₀_sub (b : IsBundle E) (w) (l : Y ≤ X) : sz (chi w) Y ≤ h₀ (X : C) w := by
  have := le_h₀ (bundle_mono b X.arrow) w (preimg X.arrow Y)
  rwa [← sz_img _ X.arrow, subobjectImage_preimg, img_arrow, inf_of_le_right l] at this

theorem exists_h₀_sub (b : IsBundle E) (w) (X : Subobject E) : ∃ Y ≤ X, sz (chi w) Y = h₀ (X : C) w :=
  let ⟨Y, h⟩ := exists_h₀ (bundle_mono b X.arrow) w
  ⟨subobjectImage X.arrow Y, le_iff_elems.2 fun _ h => (mem_img.1 h).imp fun _ => And.right, (sz_img ..).trans h⟩

theorem h₀_sub_le (b : IsBundle E) (X : Subobject E) (l : v ≤ w) : h₀ (X : C) w ≤ h₀ E v + (w - v) * sz rank X := by
  obtain ⟨Y, k, e⟩ := exists_h₀_sub b w X
  have := le_h₀ b v Y
  simp only [sz, chi] at e this; nlinarith [rank_mono k]

theorem h₀_le_add (f : E ⟶ F) (g : E ⟶ G) (b : IsBundle F) (b' : IsBundle G) (h : ∀ a, el f a = 0 → el g a = 0 → a = 0) (w) : h₀ E w ≤ h₀ F w + h₀ G w := by
  obtain ⟨Y, e⟩ := exists_h₀ (bundle_ext f g b b' h) w
  have := sz_add (chi w) g (Y ⊓ ker f)
  rw [show Y ⊓ ker f ⊓ ker g = ⊥ from ext_elems (by aesop), sz_bot] at this
  linarith [sz_add (chi w) f Y, le_h₀ b w (subobjectImage f Y), le_h₀ b' w (subobjectImage g (Y ⊓ ker f))]

def defect (f : E ⟶ F) (w : ℝ) := h₀ (ker f : C) w + chi w F - chi w E

theorem defect_comp (b : IsBundle E) (b' : IsBundle F) (f : E ⟶ F) (g : F ⟶ G) (w) : defect (f ≫ g) w ≤ defect f w + defect g w := by
  obtain ⟨Y, l, e⟩ := exists_h₀_sub b w (ker (f ≫ g))
  unfold defect
  linarith [sz_add (chi w) f Y, le_h₀_sub b w (inf_le_right (a := Y) (b := ker f)), le_h₀_sub b' w (img_le_iff.2 (l.trans (preimg_preimg ..).ge))]

theorem defect_le (b : IsBundle E) (b' : IsBundle F) (f : E ⟶ F) (g : F ⟶ G) (w) : defect g w ≤ defect (f ≫ g) w + h₁ F w := by
  obtain ⟨Y, l, e⟩ := exists_h₀_sub b' w (ker g)
  have := le_h₀_sub (Y := preimg f Y) (X := ker (f ≫ g)) b w (by simp_all [le_iff_elems])
  unfold defect; linarith [sz_preimg (chi w) f Y, le_h₀ b' w (subobjectImage f ⊤ ⊔ Y), h₁_eq_chi b' w]

theorem h₁_ker (b : IsBundle E) (b' : IsBundle F) (f : E ⟶ F) (w) : h₁ (ker f : C) w ≤ defect f w + h₁ F w := by
  rw [h₁_eq_chi b', h₁_eq_chi (bundle_mono b (ker f).arrow), defect]; linarith [sz_ker (chi w) f, le_h₀ b' w (subobjectImage f ⊤)]

theorem defect_pull (b : IsBundle E) (b' : IsBundle F) (bK : IsBundle K) {c : E ⟶ F} {g : G ⟶ F} {p : K ⟶ E} {q : K ⟶ G}
    (h : ∀ a, el p a = 0 → el q a = 0 → a = 0) (s : chi w K = chi w E + chi w G) : defect ((ker (p ≫ c + q ≫ g)).arrow ≫ q) w ≤ defect c w + h₁ F w := by
  have z a : el (p ≫ c + q ≫ g) (el (ker (p ≫ c + q ≫ g)).arrow a) = 0 := mem_bot.1 (mem_preimg.1 ⟨a, rfl⟩)
  have k := sz_ker (chi w) (p ≫ c + q ≫ g)
  generalize ker (p ≫ c + q ≫ g) = P at *
  obtain ⟨Y, l, e⟩ := exists_h₀_sub (bundle_mono bK P.arrow) w (ker (P.arrow ≫ q))
  simp only [le_iff_elems, mem_preimg, mem_bot, elementMap_comp₂] at l
  have a := sz_add (chi w) (P.arrow ≫ p) Y
  rw [show Y ⊓ ker (P.arrow ≫ p) = ⊥ from le_bot_iff.1 (by simpa [le_iff_elems, -le_bot_iff] using fun a m e => h _ e (l a m)), sz_bot] at a
  have := le_h₀_sub (Y := subobjectImage (P.arrow ≫ p) Y) (X := ker c) b w (img_le_iff.2 (le_iff_elems.2 fun a m => by simpa [l a m] using z a))
  unfold defect; linarith [le_h₀ b' w (subobjectImage (p ≫ c + q ≫ g) ⊤), h₁_eq_chi b' w]

theorem defect_exact (b : IsBundle E) {k : K ⟶ E} {f : E ⟶ F} (h : IsShortExact k f) (w) : defect f w ≤ h₁ K w := by
  obtain ⟨_, _, h⟩ := isShortExact_iff.1 h
  obtain ⟨Y, l, e⟩ := exists_h₀_sub b w (ker f)
  have := le_h₀ (bundle_mono b k) w (preimg k Y)
  rw [← sz_img _ k, subobjectImage_preimg, img_eq_ker h, inf_of_le_right l] at this
  rw [defect, h₁_eq_chi (bundle_mono b k)]; linarith [adds (chi w) h]

theorem exists_h₀_quot (b : IsSubbundle X) (w) : ∃ Y, X ≤ Y ∧ h₀ (cokernel X.arrow) w = sz (chi w) Y - sz (chi w) X ∧
    h₁ (cokernel X.arrow) w = sz (chi w) Y - chi w E := by
  obtain ⟨Y, e⟩ := exists_h₀ b w
  have a := sz_preimg (chi w) (cokernel.π _) Y
  rw [show subobjectImage (cokernel.π X.arrow) ⊤ = ⊤ from ext_elems fun a => by simpa using elements_surjective_of_epi _ a, top_sup_eq, sz_top] at a
  refine ⟨preimg (cokernel.π _) Y, le_iff_elems.2 fun a m => by simp [cokernel_eq_zero.2 m], ?_, ?_⟩
  · linarith [adds (chi w) (isShortExact_iff.1 (isShortExact_arrow X)).2.2]
  · linarith [h₁_eq_chi b w]

end GaussianFoundations.Cat.Build
end
end

-- Integers/Chebotarev.lean
section
noncomputable section
namespace GaussianFoundations.Integers
open Filter Topology MeasureTheory Set Metric

class HasFrobenius : Prop where
  out {L : Lin} [World L] [Sheaves L] [Places L] [HasCopies L] {Θ : Theta L} {Z : Flow} (N : Cover Θ Z) : Z.Lie → ∃ (p₀ : ℕ) (Fr : ℕ → Z),
    (∀ p, Z.pos (Fr p) = Real.log p) ∧ (∀ᶠ x in likely Θ.primes, ∃ u ∈ N.act.periods x.2, IsConj (Fr x.1) u) ∧ Zeros.EulerProducts p₀ Fr

variable {L : Lin} [World L] [Sheaves L] [Places L] [HasCopies L] {Θ : Theta L} {Z : Flow}

theorem Cover.dense_periods [HasFrobenius] (N : Cover Θ Z) (lie : Z.Lie) {Q : Z → Prop}
    (h : ∀ᶠ x in most Θ.primes, ∀ u ∈ N.act.periods x.2, Z.pos u = Real.log x.1 → Q u) (z : Z) {r : ℝ} (r0 : 0 < r) :
    ∀ᶠ t in atTop, ∃ u w, Q u ∧ IsConj z w ∧ dist (u * Z.real (-t)) w < r := by
  obtain ⟨p₀, Fr, pos, conj, -, cheb⟩ := HasFrobenius.out N lie
  have bad : HoldsForMostPlaces Θ.primes fun x => ∃ u, Q u ∧ IsConj (Fr x.1) u := most_iff.2 <| by
    filter_upwards [h, most_le_likely conj] with x h ⟨u, m, c⟩
    exact ⟨u, h u m (by obtain ⟨w, rfl⟩ := isConj_iff.1 c; simp [pos]), c⟩
  let f (y : Z) := max 0 (r - infDist y (conjugatesOf z))
  have ne : (conjugatesOf z).Nonempty := ⟨z, IsConj.refl z⟩
  have near {y} (h : f y ≠ 0) : ∃ w, IsConj z w ∧ dist y w < r := (infDist_lt_iff ne).1 (by simpa [f] using h)
  have slab {y} (h : f y ≠ 0) : |Z.pos y - Z.pos z| < r := by
    obtain ⟨_, c, l⟩ := near h
    obtain ⟨w, rfl⟩ := isConj_iff.1 c
    simpa using (Z.abs_pos_sub_le ..).trans_lt l
  have c : Continuous f := by fun_prop
  have s : HasCompactSupport f := .of_support_subset_isCompact (Z.isCompact_preimage_pos (isCompact_closedBall _ _)) fun _ h => (slab h).le
  have move {w} (c : IsConj z w) x : IsConj z (x * w * x⁻¹) := c.trans (isConj_iff.2 ⟨x, rfl⟩)
  have le x y : infDist (x * y) (conjugatesOf z) ≤ infDist (y * x) (conjugatesOf z) := (le_infDist ne).2 fun w m =>
    (infDist_le_dist_of_mem (s := conjugatesOf z) (move m x)).trans_eq (by rw [← dist_mul_right _ _ x]; simp [mul_assoc])
  have mass : 0 < ∫ y, f y := c.integral_pos_of_hasCompactSupport_nonneg_nonzero s (fun _ => le_max_left ..) (x := z)
    (by simpa [f, infDist_zero_of_mem (show z ∈ conjugatesOf z from .refl z)])
  have small := (((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (bad (2 * r))).comp (tendsto_atTop_add_const_right _ (Z.pos z - r) tendsto_id)).mul_const r
  filter_upwards [small.eventually_lt (cheb f c s fun x y => by simp only [f, (le x y).antisymm (le y x)]) (by simpa)] with t l
  contrapose! l
  rw [tsum_eq_sum (s := primesIn (2 * r) (t + (Z.pos z - r))) fun p m => mul_eq_zero_of_right _ (by_contra fun h => m (by
    have := slab h; simp [pos, abs_lt] at this ⊢; constructor <;> linarith))]
  simp only [Function.comp, id, window_apply]
  rw [ENNReal.toReal_sum (fun _ _ => by finiteness), Finset.sum_mul]
  refine Finset.sum_le_sum fun p _ => ?_
  by_cases h : f (Fr p * Z.real (-t)) = 0
  · rw [h, mul_zero]; positivity
  obtain ⟨w, c, d⟩ := near h
  have n u (q : Q u) : ¬IsConj (Fr p) u := fun k => by
    obtain ⟨x, rfl⟩ := isConj_iff.1 k
    refine (l _ _ q (move c x)).not_gt ?_
    rwa [mul_assoc _ x⁻¹, ← Z.real_comm _ x⁻¹, ← mul_assoc, dist_mul_right, mul_assoc, dist_mul_left]
  simp only [mem_ofPred_eq, eq_true n, not_false_eq_true, ofPred_true, measure_univ, mul_one, ENNReal.toReal_ofReal (weight_pos p).le]
  exact mul_le_mul_of_nonneg_left (max_le r0.le (sub_le_self _ infDist_nonneg)) (weight_pos p).le

theorem eq_top_of_isConj {G : Type} [Group G] [Finite G] {H : Subgroup G} (h : ∀ g, ∃ k ∈ H, IsConj k g) : H = ⊤ := by
  have s : Function.Surjective fun x : (G ⧸ H) × H => x.1.out * x.2 * x.1.out⁻¹ := fun g => by
    obtain ⟨k, m, c⟩ := h g
    obtain ⟨w, rfl⟩ := isConj_iff.1 c
    obtain ⟨j, e⟩ := QuotientGroup.mk_out_eq_mul H w
    exact ⟨(w, j⁻¹ * ⟨k, m⟩ * j), by simp [e, mul_assoc]⟩
  have i := (s.bijective_of_nat_card_le (by rw [Nat.card_prod, ← H.card_eq_card_quotient_mul_card_subgroup])).1
  exact QuotientGroup.subgroup_eq_top_of_subsingleton H ⟨fun a b => congrArg Prod.fst (@i (a, 1) (b, 1) (by simp))⟩

end GaussianFoundations.Integers
end
end

