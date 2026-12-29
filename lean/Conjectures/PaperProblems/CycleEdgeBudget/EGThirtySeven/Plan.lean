import Conjectures.PaperProblems.CycleEdgeBudget.EGThirtySeven.Terminal
import Conjectures.PaperProblems.CycleEdgeBudget.EGPiece.Constants
import Conjectures.PaperProblems.CycleEdgeBudget.EGScale.Descendants

namespace CyclePartitionProof

/-!
Reuse the variable-rate hierarchy while retaining the actual multiplicity
bound at each reverse index, including the seven bottom transitions.
-/

namespace EGThirtySeven
open SimpleGraph Finset EGScale
open EGReview (Box Boxes boxOrder boxUnion familyCost partCost Parts)
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Index m is the first terminal state, after m scales. -/
structure Plan (s : ℕ → Scale V) (m : ℕ) : Prop where
  start : (Fintype.card V : ℝ) ≤ (s 0).D
  stop : (s m).D ≤ 2 ^ 74
  paid : ∀ j < m, (s j).rate = price (m - (j + 1))
  ready : ∀ j < m, (s j).Ready (s (j + 1)).D
  overlap : ∀ j < m, (s j).e = (1/2) ^ (m - (j+1))
  ratio : ∀ j, j + 1 < m → (s j).e ≤ 1 / 2 * (s (j + 1)).e


variable {s : ℕ → Scale V} {m : ℕ} {G : SimpleGraph V} {r : Run V}

theorem Plan.initial (hs : Plan s m) (G : SimpleGraph V) :
    Admitted (s 0).D (univ, G) := by
  refine ⟨fun _ _ => mem_univ _, ?_⟩
  have hdeg : 2 * G.edgeFinset.card ≤ Fintype.card V * Fintype.card V := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    calc
      _ ≤ ∑ _ : V, Fintype.card V := sum_le_sum (fun v _ => (G.degree_lt_card_verts v).le)
      _ = _ := by rw [sum_const, card_univ, smul_eq_mul]
  rw [edgeFinset_card, Set.fintypeCard_eq_ncard] at hdeg
  change 2 * (G.edgeSet.ncard : ℝ) ≤ (s 0).D * (univ : Finset V).card
  rw [card_univ]
  exact le_trans (by exact_mod_cast hdeg)
    (mul_le_mul_of_nonneg_right hs.start (by positivity : 0 ≤ (Fintype.card V : ℝ)))

/-- All choices are made independently on each assigned parent graph. -/
theorem Plan.run (hs : Plan s m) (G : SimpleGraph V) :
    ∃ r : Run V, r.Valid G s m := by
  have choose_step (j : ℕ) (B : List (Box V)) :
      ∃ t : List (Child V) × ℕ, j < m → (∀ b ∈ B, Admitted (s j).D b) →
        Layer (s j) (s (j + 1)).D B t.1 t.2 := by
    by_cases h : j < m ∧ ∀ b ∈ B, Admitted (s j).D b
    · obtain ⟨L, k, hl⟩ := layer_exists (hs.ready _ h.1) B h.2
      exact ⟨(L, k), fun _ _ => hl⟩
    · exact ⟨([], 0), fun hj hb => (h ⟨hj, hb⟩).elim⟩
  choose step hstep using choose_step
  let B : ℕ → List (Box V) :=
    Nat.rec [(univ, G)] (fun i L => (step i L).1.map Child.next)
  have hB (j : ℕ) (hj : j ≤ m) : ∀ b ∈ B j, Admitted (s j).D b := by
    induction j with
    | zero =>
      intro b hb
      have he : b = (univ, G) := List.mem_singleton.mp hb
      exact he.symm ▸ hs.initial G
    | succ j ih => exact (hstep j (B j) hj (ih (by omega))).admitted
  let r : Run V := ⟨B, fun j => (step j (B j)).1, fun j => (step j (B j)).2⟩
  exact ⟨r, rfl, fun j hj => hstep j (B j) hj (hB j hj.le), fun _ _ => rfl⟩

theorem admitted (hr : r.Valid G s m) (hs : Plan s m) (j : ℕ) (hj : j ≤ m) :
    ∀ b ∈ r.boxes j, Admitted (s j).D b := by
  cases j with
  | zero =>
    rw [hr.start, List.forall_mem_singleton]
    exact hs.initial G
  | succ j =>
    rw [hr.next j hj]
    exact (hr.layer j hj).admitted


theorem caps (hr : r.Valid G s m) (hs : Plan s m) (j : ℕ) (hj : j < m) :
    (Fintype.card V : ℝ) ≤ r.size (j + 1) ∧
    r.size (j + 1) ≤ (1 + 0.016 * (s j).e) * Fintype.card V ∧
    r.charge (j + 1) ≤ 0.51 * (s j).e * Fintype.card V := by
  refine order_caps (by positivity) (fun i => (s i).e) r.size r.charge
    (by simp [Run.size, hr.start, boxOrder]) (by simp [Run.charge]) ?_ hs.ratio ?_ j hj
  · exact fun i hi => ⟨(hs.ready i hi).small.le, (hs.ready i hi).unit⟩
  · intro i hi
    obtain ⟨hlo, hhi, hk⟩ := (hr.layer i hi).order
    rw [← hr.next i hi] at hlo hhi
    refine ⟨Nat.cast_le.mpr hlo, hhi, ?_⟩
    rw [Run.charge, sum_range_succ]
    exact add_le_add (le_refl _) hk


theorem mass_cap (hr : r.Valid G s m) (hs : Plan s m) (j : ℕ) (hj : j < m) :
    r.mass (m - (j+1)) ≤ (1 + 0.016 * (1/2)^j) * Fintype.card V := by
  let i := m - (j+1)
  have hi : i < m := by unfold i; omega
  have hm := (hr.layer i hi).cost.1
  rw [← hr.next i hi] at hm
  have hc := (caps hr hs i hi).2.1
  rw [hs.overlap i hi, show m - (i+1) = j by unfold i; omega] at hc
  exact (Nat.cast_le.mpr hm).trans hc

/-- Pay the final low-average boxes at their actual order and bound the
total stripped cycles. This is the finish inequality for the original graph. -/
theorem finish (hr : r.Valid G s m) (hs : Plan s m) :
    (partCost G : ℝ) ≤ (0.51 + 1.016 * 26.3) * Fintype.card V + r.spent s m := by
  have ht := family_terminal (r.boxes m) hs.stop (admitted hr hs m le_rfl)
  have hc := hr.cost m le_rfl
  change (familyCost (r.boxes m) : ℝ) ≤ 26.3 * r.size m at ht
  cases m with
  | zero =>
    have h0 : r.size 0 = Fintype.card V := by simp [Run.size, hr.start, boxOrder]
    have hz : r.charge 0 = 0 := by simp [Run.charge]
    linarith only [hc, ht, h0, hz, Nat.cast_nonneg (α := ℝ) (Fintype.card V)]
  | succ j =>
    obtain ⟨_, hsize, hcy⟩ := caps hr hs j (by omega)
    linarith only [hc, ht, hsize, hcy, mul_le_mul_of_nonneg_right
      (hs.ready j (by omega)).unit (Nat.cast_nonneg (α := ℝ) (Fintype.card V))]

/-- Bound the multiplicity at a fixed later level. -/
theorem descendant_order {i t : ℕ} {B E : List (Box V)} {p : ℝ}
    (h : Segment s i B t E p) (hs : Plan s m) (ht : t ≤ m) :
    (boxOrder E : ℝ) ≤ 1.016 * boxOrder B := by
  suffices aux : (boxOrder E = boxOrder B) ∨
      ∃ j, t = j + 1 ∧ (boxOrder E : ℝ) ≤ (1 + 0.016 * (s j).e) * boxOrder B by
    rcases aux with he | ⟨j, rfl, he⟩
    · rw [he]
      linarith only [Nat.cast_nonneg (α := ℝ) (boxOrder B)]
    · exact he.trans (mul_le_mul_of_nonneg_right
        (by linarith only [(hs.ready j ht).unit]) (by positivity))
  induction h with
  | refl => exact .inl rfl
  | @step j A L k p _ last ih =>
    refine .inr ⟨j, rfl, last.order.2.1.trans ?_⟩
    have he := (hs.ready j ht).small
    have he' := (hs.ready j ht).unit
    have hp : (boxOrder A : ℝ) ≤ (1 + 0.016 * (1 / 2 * (s j).e)) * boxOrder B := by
      rcases ih (by omega) with heq | ⟨l, rfl, hle⟩
      · rw [heq]
        exact le_mul_of_one_le_left (by positivity) (by linarith only [he])
      · exact hle.trans (mul_le_mul_of_nonneg_right
          (by linarith only [hs.ratio l ht]) (by positivity))
    apply le_trans (mul_le_mul_of_nonneg_left hp (by positivity))
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (by linarith only [he, mul_nonneg he.le (sub_nonneg.mpr he')]) (by positivity)


end EGThirtySeven

end CyclePartitionProof
