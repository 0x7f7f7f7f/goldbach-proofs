import Mathlib
import Conjectures.PaperProblems.CycleEdgeBudget.EGReview.BoxCost
import Conjectures.PaperProblems.CycleEdgeBudget.EGReview.Spares
import Conjectures.PaperProblems.CycleEdgeBudget.EGReview.Partitions

namespace CyclePartitionProof

/-! Piece counts and accumulated order and cycle costs for successive scales. -/

namespace EGReview
open SimpleGraph Finset

variable {V : Type*} [DecidableEq V]

/-- Total order of the expanding pieces in one box. -/
def pieceOrder (L : List (Finset V)) : ℕ := (L.map Finset.card).sum

private theorem piece_order_le {L : List (Finset V)} (hd : L.Pairwise Disjoint)
    (S : Finset V) (hs : ∀ A ∈ L, A ⊆ S) : pieceOrder L ≤ S.card := by
  induction L generalizing S with
  | nil => exact Nat.zero_le _
  | cons A L ih =>
    obtain ⟨ha, hl⟩ := List.pairwise_cons.mp hd
    have hA := hs A (by simp)
    have hL : pieceOrder L ≤ (S \ A).card := by
      apply ih hl
      intro B hb u hu
      exact mem_sdiff.mpr ⟨hs B (List.mem_cons_of_mem _ hb) hu,
        fun hx => Finset.disjoint_left.mp (ha B hb) hx hu⟩
    change A.card + pieceOrder L ≤ _
    rw [Nat.add_comm]
    exact (Nat.add_le_add_right hL _).trans_eq (card_sdiff_add_card_eq_card hA)

omit [DecidableEq V] in
private theorem order_lower (L : List (Finset V)) {h : ℝ}
    (hl : ∀ A ∈ L, h ≤ (A.card : ℝ)) : h * L.length ≤ (pieceOrder L : ℝ) := by
  induction L with
  | nil => simp [pieceOrder]
  | cons A L ih =>
    have h1 := hl A (by simp)
    have h2 := ih (fun B hb => hl B (List.mem_cons_of_mem _ hb))
    change h * ((A :: L).length : ℝ) ≤ ((A.card + pieceOrder L : ℕ) : ℝ)
    rw [List.length_cons, Nat.cast_add, Nat.cast_one, Nat.cast_add]
    linarith

theorem CutPlan.counts [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset V} {h : ℝ} {L : List (Finset V)} (hp : CutPlan G S h L) :
    h * L.length ≤ (pieceOrder L : ℝ) ∧ pieceOrder L ≤ S.card :=
  ⟨order_lower _ hp.large, piece_order_le hp.disjoint S hp.inside⟩

private theorem sum_round_down {α : Type*} (L : List α) (w : α → ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ((L.map fun x => ⌊r * w x⌋₊).sum : ℝ) ≤ r * (L.map w).sum := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, mul_add]
    exact add_le_add (Nat.floor_le (by positivity)) ih

/-- Per-box costs can be paid at a common real rate with no rounding loss. -/
theorem Boxes.aggregate {G : SimpleGraph V} {S : Finset V} {Y : ℕ} {B : List (Box V)}
    (hb : Boxes G S Y B) {r : ℝ} (hr : 0 ≤ r)
    (hparts : ∀ b ∈ B, ∃ k : ℕ, Parts (b.2.induce (b.1 : Set V)) k ∧ (k : ℝ) ≤ r * b.1.card) :
    ∃ n : ℕ, Parts G n ∧ (n : ℝ) ≤ r * boxOrder B := by
  let f (b : Box V) := ⌊r * b.1.card⌋₊
  refine ⟨_, hb.parts f ?_, sum_round_down B (fun b => b.1.card) hr⟩
  intro b h
  obtain ⟨k, hk, hcost⟩ := hparts b h
  exact hk.mono (Nat.le_floor hcost)

/-- Apply the low-average theorem separately to all terminal boxes. -/
theorem Boxes.terminal [Fintype V] {G : SimpleGraph V} {S : Finset V}
    {Y : ℕ} {B : List (Box V)} (hb : Boxes G S Y B)
    (havg : ∀ b ∈ B, 2 * (b.2.edgeSet.ncard : ℝ) ≤ 2 ^ 144 * (b.1.card : ℝ)) :
    ∃ n : ℕ, Parts G n ∧ (n : ℝ) ≤ 50.6 * boxOrder B := by
  classical
  apply hb.aggregate (by norm_num)
  intro b h
  let K := b.2.induce (b.1 : Set V)
  have hc : Fintype.card (b.1 : Set V) = b.1.card := Fintype.card_coe _
  have he := card_edgeFinset_induce_of_support_subset (hb.supported b h)
  simp only [edgeFinset_card, Set.fintypeCard_eq_ncard] at he
  have hk : 2 * (K.edgeFinset.card : ℝ) ≤ 2 ^ 144 * (Fintype.card (b.1 : Set V) : ℝ) := by
    rw [hc, edgeFinset_card, Set.fintypeCard_eq_ncard, he]
    exact havg b h
  simpa only [hc] using parts_low_average K hk

/-- Split one box, use a local piece theorem on its expanding parts,
and retain a full next-scale graph. A partition of that graph extends
at the actual total piece cost, with all multiplicities counted. -/
theorem cut_and_pass [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (hsupp : G.support ⊆ (S : Set V)) {h Y D : ℝ}
    (hh : 0 < h) (hy : h ≤ Y) (hs : (S.card : ℝ) ≤ Y)
    (hD : h * (2 + Real.logb 2 (Y / h)) + 2 ≤ D)
    (piece : ∀ A ⊆ S, h ≤ (A.card : ℝ) → ExpandingOn G A h →
      ∃ E : SimpleGraph (A : Set V), E ≤ G.induce (A : Set V) ∧ E.edgeSet.ncard ≤ A.card ∧
        ∃ k : ℕ, Parts (G.induce (A : Set V) \ E) k ∧ (k : ℝ) ≤ 1.06 * A.card) :
    ∃ (L : List (Finset V)) (R : SimpleGraph V) (k : ℕ), CutPlan G S h L ∧
      R ≤ G ∧ R.support ⊆ (S : Set V) ∧ 2 * (R.edgeSet.ncard : ℝ) ≤ D * S.card ∧
      (k : ℝ) ≤ 1.06 * pieceOrder L ∧ ∀ n, Parts R n → Parts G (n + k) := by
  classical
  obtain ⟨L, hp⟩ := cut_plan G S hh
  have pick (A : Finset V) : ∃ E : SimpleGraph (A : Set V), A ∈ L →
      E ≤ G.induce (A : Set V) ∧ E.edgeSet.ncard ≤ A.card ∧
        ∃ k : ℕ, Parts (G.induce (A : Set V) \ E) k ∧ (k : ℝ) ≤ 1.06 * A.card := by
    by_cases ha : A ∈ L
    · obtain ⟨E, he⟩ := piece A (hp.inside A ha) (hp.large A ha) (hp.expands A ha)
      exact ⟨E, fun _ => he⟩
    · exact ⟨⊥, fun h => (ha h).elim⟩
  choose E hE using pick
  obtain ⟨R, hr, hrs, _, _, hbound, hlift⟩ :=
    hp.pass hsupp hh hy hs hD E (fun A ha => (hE A ha).1) (fun A ha => (hE A ha).2.1)
  let f (A : Finset V) := ⌊(1.06 : ℝ) * A.card⌋₊
  refine ⟨L, R, (L.map f).sum, hp, hr, hrs, hbound,
    sum_round_down L Finset.card (by norm_num), ?_⟩
  intro n hn
  refine hlift f n hn ?_
  intro A ha
  obtain ⟨k, hk, hcost⟩ := (hE A ha).2.2
  exact hk.mono (Nat.le_floor hcost)

/-- A direct induction closes the order and cumulative cycle costs. -/
private theorem accumulate {n e x y c d : ℝ} (hn : 0 ≤ n) (he : 0 ≤ e) (he1 : e ≤ 1)
    (hx : x ≤ (1 + 0.018 * (49 / 64 * e)) * n)
    (hc : c ≤ 1.09 * (49 / 64 * e) * n)
    (hy : y ≤ (1 + 0.004 * e) * x) (hd : d ≤ c + x * e / 4) :
    y ≤ (1 + 0.018 * e) * n ∧ d ≤ 1.09 * e * n := by
  have hpoly : (1 + 0.004 * e) * (1 + 0.018 * (49 / 64 * e)) ≤ 1 + 0.018 * e := by
    linarith only [he, mul_nonneg he (sub_nonneg.mpr he1)]
  have hsmall : x ≤ 1.018 * n :=
    hx.trans (mul_le_mul_of_nonneg_right (by linarith only [he1]) hn)
  constructor
  · refine hy.trans ((mul_le_mul_of_nonneg_left hx (by positivity)).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hpoly hn
  · linarith only [hc, hd, mul_le_mul_of_nonneg_right hsmall he, mul_nonneg hn he]

/-- N and C are indexed by the number of completed levels. The bounds
hold at each fixed depth, also for a subtree starting inside one box. -/
theorem hierarchy_caps {n : ℝ} (hn : 0 ≤ n) {m : ℕ} (e N C : ℕ → ℝ)
    (hn0 : N 0 = n) (hc0 : C 0 = 0)
    (he : ∀ j < m, 0 ≤ e j ∧ e j ≤ 1)
    (hratio : ∀ j, j + 1 < m → e j ≤ (49 / 64) * e (j + 1))
    (hstep : ∀ j < m, N j ≤ N (j + 1) ∧
      N (j + 1) ≤ (1 + 0.004 * e j) * N j ∧ C (j + 1) ≤ C j + N j * e j / 4)
    (j : ℕ) (hj : j < m) :
    n ≤ N (j + 1) ∧ N (j + 1) ≤ (1 + 0.018 * e j) * n ∧
      C (j + 1) ≤ 1.09 * e j * n := by
  induction j with
  | zero =>
    obtain ⟨hlo, hup, hc⟩ := hstep 0 hj
    obtain ⟨he0, he1⟩ := he 0 hj
    refine ⟨hn0.ge.trans hlo, accumulate hn he0 he1 ?_ ?_ hup hc⟩
    · rw [hn0]
      exact le_mul_of_one_le_left hn (by linarith only [he0])
    · rw [hc0]
      positivity
  | succ j ih =>
    obtain ⟨hlo, hup, hc⟩ := hstep (j + 1) hj
    obtain ⟨he0, he1⟩ := he (j + 1) hj
    obtain ⟨hnj, hnj', hcj⟩ := ih (by omega)
    have hratio' := hratio j hj
    refine ⟨hnj.trans hlo, accumulate hn he0 he1 ?_ ?_ hup hc⟩
    · exact hnj'.trans (mul_le_mul_of_nonneg_right (by linarith only [hratio']) hn)
    · exact hcj.trans (mul_le_mul_of_nonneg_right (by linarith only [hratio']) hn)

/-- The terminal cost estimate with the constants used by the stopping argument. -/
theorem hierarchy_finish {n q N C M e : ℝ} (hn : 0 ≤ n) (he : e ≤ 1)
    (hN : N ≤ (1 + 0.018 * e) * n) (hC : C ≤ 1.09 * e * n)
    (hq : q ≤ C + 1.06 * M + 50.6 * N) :
    q ≤ (1.09 + 1.018 * 50.6) * n + 1.06 * M := by
  linarith only [hN, hC, hq, mul_le_mul_of_nonneg_right he hn]

/-- The chosen scales give exactly the backwards ratio used above. -/
theorem scale_ratio {v : ℝ} :
    (64 / v) ^ 2 = 49 / 64 * (64 / (7 / 8 * v)) ^ 2 := by
  by_cases h : v = 0
  · simp [h]
  field_simp
  ring

end EGReview

end CyclePartitionProof
