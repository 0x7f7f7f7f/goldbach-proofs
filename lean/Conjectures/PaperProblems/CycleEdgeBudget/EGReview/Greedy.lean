import Mathlib
import Conjectures.PaperProblems.CycleEdgeBudget.EGReview.LongCycle

namespace CyclePartitionProof

/-! Greedy long-cycle removal and a certified cost for low average degree. -/

namespace EGReview
open SimpleGraph Finset

noncomputable section

/-- The potential is linear below one edge per vertex. -/
def budget (s m : ℝ) : ℝ :=
  if m ≤ s then m else s + s / 2 * Real.log (m / s)

/-- Deleting at least the average degree in edges pays for one cycle,
including a deletion across the change of formula at s. -/
theorem budget_drop {s m r : ℝ} (hs : 0 < s) (hm : s < m)
    (h : 2 * m ≤ (m - r) * s) : budget s r + 1 ≤ budget s m := by
  let w := max s r
  have hw : 0 < w := hs.trans_le (le_max_left _ _)
  have hwr : r ≤ w := le_max_right _ _
  have hm' : 0 < m := hs.trans hm
  have he : budget s r = s + s / 2 * Real.log (w / s) - (w - r) := by
    by_cases hr : r ≤ s
    · rw [budget, ite_eq_left hr, show w = s from max_eq_left hr, Real.log_div_self]
      ring
    · rw [budget, ite_eq_right hr, show w = r from max_eq_right (le_of_not_ge hr)]
      ring
  have ht : m * (Real.log (w / s) - Real.log (m / s)) ≤ w - m := by
    rw [← Real.log_div (div_pos hw hs).ne' (div_pos hm' hs).ne',
      div_div_div_cancel_right₀ hs.ne']
    refine (mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos hw hm')) hm'.le).trans ?_
    rw [mul_sub, mul_div_cancel₀ _ hm'.ne', mul_one]
  rw [he, budget, ite_eq_right (not_le_of_gt hm)]
  apply (mul_le_mul_iff_right₀ (show 0 < 2 * m by positivity)).mp
  linarith only [h, mul_le_mul_of_nonneg_left ht hs.le,
    mul_nonneg (sub_nonneg.mpr hwr) (show 0 ≤ 2 * m - s by linarith)]

/-- The last scale has average degree at most 2^144. -/
theorem budget_low_average {s m : ℝ} (hs : 0 ≤ s)
    (h : 2 * m ≤ 2 ^ 144 * s) : budget s m ≤ 50.6 * s := by
  rw [budget]
  split
  · linarith
  · rename_i hm
    have hs' : 0 < s := by
      by_contra! he
      rw [le_antisymm he hs, mul_zero] at h
      linarith
    have hq : m / s ≤ 2 ^ 143 := (div_le_iff₀ hs').mpr (by linarith)
    have hl := Real.log_le_log (div_pos (hs'.trans (lt_of_not_ge hm)) hs') hq
    rw [Real.log_pow] at hl
    norm_num at hl
    have hb : 1 + Real.log (m / s) / 2 ≤ 50.6 := by
      linarith only [hl, Real.log_two_lt_d9]
    linarith only [mul_le_mul_of_nonneg_right hb hs]

end

variable {V : Type*} [DecidableEq V]

/-- A partition into at most n parts, each a singleton edge or the edge
set of a simple cycle in the ambient graph. -/
def Parts (G : SimpleGraph V) (n : ℕ) : Prop :=
  ∃ L : List (Finset (Sym2 V)), L.length ≤ n ∧ L.Pairwise Disjoint ∧
    (∀ e, e ∈ G.edgeSet ↔ ∃ S ∈ L, e ∈ S) ∧
    ∀ S ∈ L, S.card = 1 ∨ ∃ (v : V) (p : G.Walk v v), p.IsCycle ∧ S = p.edges.toFinset

variable {G : SimpleGraph V} {n : ℕ}

theorem Parts.mono {n' : ℕ} (h : Parts G n) (hle : n ≤ n') : Parts G n' := by
  obtain ⟨L, hl, hL⟩ := h
  exact ⟨L, hl.trans hle, hL⟩

theorem Parts.singletons (G : SimpleGraph V) [Fintype G.edgeSet] : Parts G G.edgeFinset.card := by
  refine ⟨G.edgeFinset.toList.map (fun e => ({e} : Finset (Sym2 V))), by simp, ?_, ?_, ?_⟩
  · rw [List.pairwise_map]
    apply G.edgeFinset.nodup_toList.pairwise_of_forall_ne
    intro u _ v _ huv
    exact disjoint_singleton.mpr huv
  · intro e
    simp
  · intro S hS
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hS
    exact .inl (card_singleton _)

/-- Restore a removed simple cycle, lifting each remaining part into the
original graph without changing its edges. -/
theorem Parts.add_cycle {x : V} {p : G.Walk x x} (hp : p.IsCycle)
    (h : Parts (G.deleteEdges p.edges.toFinset) n) : Parts G (n + 1) := by
  let T := p.edges.toFinset
  obtain ⟨L, hL, hdis, hcover, hgood⟩ := h
  have hrest (e) : (e ∈ G.edgeSet ∧ e ∉ T) ↔ ∃ S ∈ L, e ∈ S := by
    simpa only [edgeSet_deleteEdges, Set.mem_sdiff, Finset.mem_coe] using hcover e
  refine ⟨T :: L, by simp [hL], List.pairwise_cons.mpr ⟨?_, hdis⟩, ?_, ?_⟩
  · intro S hS
    exact disjoint_left.mpr fun e he hes => ((hrest e).mpr ⟨S, hS, hes⟩).2 he
  · intro e
    constructor
    · intro he
      by_cases et : e ∈ T
      · exact ⟨T, by simp, et⟩
      · obtain ⟨S, hS, hes⟩ := (hrest e).mp ⟨he, et⟩
        exact ⟨S, List.mem_cons_of_mem _ hS, hes⟩
    · rintro ⟨S, hS, hes⟩
      rcases List.mem_cons.mp hS with rfl | hS
      · exact p.edges_subset_edgeSet (List.mem_toFinset.mp hes)
      · exact ((hrest e).mpr ⟨S, hS, hes⟩).1
  · intro S hS
    rcases List.mem_cons.mp hS with rfl | hS
    · exact Or.inr ⟨x, p, hp, rfl⟩
    · rcases hgood S hS with h | ⟨y, q, hq, hs⟩
      · exact .inl h
      · have hle := G.deleteEdges_le T
        exact .inr ⟨y, q.mapLe hle, (Walk.isCycle_mapLe hle).mpr hq,
          by rw [Walk.edges_mapLe_eq_edges, hs]⟩

variable [Fintype V]

theorem cycle_deleted_card [DecidableRel G.Adj] {x : V} {p : G.Walk x x} (hp : p.IsCycle) :
    (G.deleteEdges p.edges.toFinset).edgeFinset.card + p.length = G.edgeFinset.card := by
  have hsub : p.edges.toFinset ⊆ G.edgeFinset :=
    fun _ he => mem_edgeFinset.mpr (p.edges_subset_edgeSet (List.mem_toFinset.mp he))
  have hc : p.edges.toFinset.card = p.length := by
    rw [List.toFinset_card_of_nodup hp.edges_nodup, Walk.length_edges]
  rw [edgeFinset_deleteEdges, card_sdiff_of_subset hsub, ← hc, Nat.sub_add_cancel (card_le_card hsub)]

private theorem greedy_aux (m : ℕ) : ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
    G.edgeFinset.card = m → ∃ k : ℕ, Parts G k ∧ (k : ℝ) ≤ budget (Fintype.card V) m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro G inst hcount
    by_cases h : m ≤ Fintype.card V
    · refine ⟨G.edgeFinset.card, Parts.singletons G, ?_⟩
      rw [hcount, budget, ite_eq_left (by exact_mod_cast h)]
    obtain ⟨x, p, hp, he⟩ := long_cycle G (by omega)
    let H := G.deleteEdges p.edges.toFinset
    have hcard : H.edgeFinset.card + p.length = m := (cycle_deleted_card hp).trans hcount
    have hthree := hp.three_le_length
    obtain ⟨k, hk, hb⟩ := ih H.edgeFinset.card (by omega) H rfl
    refine ⟨k + 1, Parts.add_cycle hp hk, ?_⟩
    have hs : 0 < (Fintype.card V : ℝ) := by
      exact_mod_cast (Fintype.card_pos_iff.mpr ⟨x⟩)
    have hstep : 2 * (m : ℝ) ≤ ((m : ℝ) - H.edgeFinset.card) * Fintype.card V := by
      have hc : (H.edgeFinset.card : ℝ) + p.length = (m : ℝ) := by exact_mod_cast hcard
      rw [show (m : ℝ) - H.edgeFinset.card = (p.length : ℝ) by linarith]
      rw [hcount] at he
      exact_mod_cast he
    rw [Nat.cast_add, Nat.cast_one]
    exact (add_le_add hb (le_refl (1 : ℝ))).trans
      (budget_drop hs (by exact_mod_cast lt_of_not_ge h) hstep)

/-- Repeated long-cycle removal pays for the entire partition, down to singleton edges. -/
theorem greedy_bound (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ k : ℕ, Parts G k ∧ (k : ℝ) ≤ budget (Fintype.card V) G.edgeFinset.card :=
  greedy_aux G.edgeFinset.card G rfl

/-- A terminal graph of low average degree costs at most 50.6 parts per vertex. -/
theorem parts_low_average (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : 2 * (G.edgeFinset.card : ℝ) ≤ 2 ^ 144 * (Fintype.card V : ℝ)) :
    ∃ k : ℕ, Parts G k ∧ (k : ℝ) ≤ 50.6 * Fintype.card V := by
  obtain ⟨k, hk, hc⟩ := greedy_bound G
  exact ⟨k, hk, hc.trans (budget_low_average (by positivity) h)⟩

/-- The order cutoff for strong induction, including the empty graph. -/
theorem base_case (G : SimpleGraph V) [DecidableRel G.Adj] (h : Fintype.card V ≤ 2 ^ 144) :
    ∃ k : ℕ, Parts G k ∧ (k : ℝ) ≤ 50.6 * Fintype.card V := by
  apply parts_low_average G
  have hc : 2 * G.edgeFinset.card ≤ 2 ^ 144 * Fintype.card V := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    calc
      _ ≤ ∑ _v : V, (2 : ℕ) ^ 144 := sum_le_sum (fun v _ => (G.degree_lt_card_verts v).le.trans h)
      _ = _ := by rw [sum_const, card_univ, smul_eq_mul, mul_comm]
  exact_mod_cast hc

private theorem strip_aux (T : ℝ) (m : ℕ) : ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
    G.edgeFinset.card = m → ∃ (H : SimpleGraph V) (k : ℕ), H ≤ G ∧
      (∀ x (p : H.Walk x x), p.IsCycle → (p.length : ℝ) < T) ∧
      (k : ℝ) * T ≤ m ∧ Parts (G \ H) k ∧ (∀ n, Parts H n → Parts G (n + k)) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro G inst hcount
    by_cases h : ∀ x (p : G.Walk x x), p.IsCycle → (p.length : ℝ) < T
    · refine ⟨G, 0, le_rfl, h, by simp, ?_, fun _ hn => hn⟩
      rw [sdiff_self]
      exact ⟨[], le_rfl, .nil, by simp, by simp⟩
    push Not at h
    obtain ⟨x, p, hp, hT⟩ := h
    let R := G.deleteEdges p.edges.toFinset
    have hcard : R.edgeFinset.card + p.length = m := (cycle_deleted_card hp).trans hcount
    have hthree := hp.three_le_length
    obtain ⟨H, k, hle, hshort, hcost, hpaid, hlift⟩ := ih R.edgeFinset.card (by omega) R rfl
    refine ⟨H, k + 1, hle.trans (G.deleteEdges_le _), hshort, ?_, ?_, ?_⟩
    · rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← hcard, Nat.cast_add]
      exact add_le_add hcost hT
    · have hsub : ∀ e ∈ p.edges, e ∈ (G \ H).edgeSet := by
        intro e he
        rw [edgeSet_sdiff]
        refine ⟨p.edges_subset_edgeSet he, fun hm => ?_⟩
        have hr : e ∈ R.edgeSet := edgeSet_subset_edgeSet.mpr hle hm
        rw [show R = G.deleteEdges p.edges.toFinset from rfl, edgeSet_deleteEdges] at hr
        exact hr.2 (List.mem_toFinset.mpr he)
      apply Parts.add_cycle ((Walk.isCycle_transfer hsub).mpr hp)
      rw [Walk.edges_transfer]
      have heq : (G \ H).deleteEdges p.edges.toFinset = R \ H := by
        apply edgeSet_injective
        unfold R
        rw [edgeSet_deleteEdges, edgeSet_sdiff, edgeSet_sdiff, edgeSet_deleteEdges]
        ext e
        simp only [Set.mem_sdiff, and_assoc, and_comm]
      rwa [heq]
    · intro n hn
      rw [← Nat.add_assoc]
      exact Parts.add_cycle hp (hlift n hn)

/-- The removed cycles form a partition of the difference itself.
This witness permits later replacement of a partition on H. -/
theorem strip_realized (G : SimpleGraph V) [DecidableRel G.Adj] (T : ℝ) :
    ∃ (H : SimpleGraph V) (k : ℕ), H ≤ G ∧
      (∀ x (p : H.Walk x x), p.IsCycle → (p.length : ℝ) < T) ∧
      (k : ℝ) * T ≤ G.edgeFinset.card ∧ Parts (G \ H) k ∧
      (∀ n, Parts H n → Parts G (n + k)) :=
  strip_aux T G.edgeFinset.card G rfl

/-- Strip all cycles of length at least T. Any partition of the remaining graph
extends to one of the original graph at a cost of at most k parts. -/
theorem strip_cycles (G : SimpleGraph V) [DecidableRel G.Adj] (T : ℝ) :
    ∃ (H : SimpleGraph V) (k : ℕ), H ≤ G ∧
      (∀ x (p : H.Walk x x), p.IsCycle → (p.length : ℝ) < T) ∧
      (k : ℝ) * T ≤ G.edgeFinset.card ∧ (∀ n, Parts H n → Parts G (n + k)) := by
  obtain ⟨H, k, le, hs, hc, _, hl⟩ := strip_realized G T
  exact ⟨H, k, le, hs, hc, hl⟩

/-- The stripping budget at a hierarchy scale with average degree at most D. -/
theorem strip_scale (G : SimpleGraph V) [DecidableRel G.Adj] {D e : ℝ}
    (hD : 0 < D) (he : 0 < e)
    (havg : 2 * (G.edgeFinset.card : ℝ) ≤ D * Fintype.card V) :
    ∃ (H : SimpleGraph V) (k : ℕ), H ≤ G ∧
      (∀ x (p : H.Walk x x), p.IsCycle → (p.length : ℝ) < 2 * D / e) ∧
      (k : ℝ) ≤ Fintype.card V * e / 4 ∧ (∀ n, Parts H n → Parts G (n + k)) := by
  obtain ⟨H, k, hle, hshort, hcost, hlift⟩ := strip_cycles G (2 * D / e)
  refine ⟨H, k, hle, hshort, ?_, hlift⟩
  rw [← mul_div_assoc, div_le_iff₀ he] at hcost
  apply (mul_le_mul_iff_right₀ hD).mp
  linarith only [hcost, mul_le_mul_of_nonneg_right havg he.le]

end EGReview

end CyclePartitionProof
