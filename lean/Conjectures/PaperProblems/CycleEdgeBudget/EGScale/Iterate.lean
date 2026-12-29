import Mathlib
import Conjectures.PaperProblems.CycleEdgeBudget.EGScale.Layer

namespace CyclePartitionProof

/-! Iterate actual finite graph transitions and extract the cumulative
inequality at every depth. All boxes retain their assigned isolated vertices. -/

namespace EGScale
open EGReview
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Price of one unit of active piece mass, indexed from the bottom. -/
def sampleExp (j : ℕ) : ℕ := min (8 + j) 12

noncomputable def sample (j : ℕ) : ℝ := (2 ^ sampleExp j : ℝ)⁻¹

noncomputable def price (j : ℕ) : ℝ := 1 + 119 * sample j

theorem price_pos (j : ℕ) : 0 < price j := by unfold price sample; positivity

/-- Index m is the first terminal state, after m scales. -/
structure Schedule (s : ℕ → Scale V) (m : ℕ) : Prop where
  start : (Fintype.card V : ℝ) ≤ (s 0).D
  stop : (s m).D ≤ 2 ^ 76
  paid : ∀ j < m, (s j).rate = price (m - (j + 1))
  ready : ∀ j < m, (s j).Ready (s (j + 1)).D
  ratio : ∀ j, j + 1 < m → (s j).e ≤ 1 / 2 * (s (j + 1)).e

structure Run (V : Type*) where
  boxes : ℕ → List (Box V)
  children : ℕ → List (Child V)
  cycles : ℕ → ℕ

structure Run.Valid (r : Run V) (G : SimpleGraph V) (s : ℕ → Scale V) (m : ℕ) : Prop where
  start : r.boxes 0 = [(univ, G)]
  layer : ∀ j < m, Layer (s j) (s (j + 1)).D (r.boxes j) (r.children j) (r.cycles j)
  next : ∀ j < m, r.boxes (j + 1) = (r.children j).map Child.next

variable {s : ℕ → Scale V} {m : ℕ} {G : SimpleGraph V} {r : Run V}

theorem Schedule.initial (hs : Schedule s m) (G : SimpleGraph V) :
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
theorem Schedule.run (hs : Schedule s m) (G : SimpleGraph V) :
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

theorem Run.Valid.admitted (hr : r.Valid G s m) (hs : Schedule s m) (j : ℕ) (hj : j ≤ m) :
    ∀ b ∈ r.boxes j, Admitted (s j).D b := by
  cases j with
  | zero =>
    rw [hr.start, List.forall_mem_singleton]
    exact hs.initial G
  | succ j =>
    rw [hr.next j hj]
    exact (hr.layer j hj).admitted

theorem Run.Valid.disjoint (hr : r.Valid G s m) (j : ℕ) (hj : j ≤ m) :
    (r.boxes j).Pairwise fun a b => Disjoint a.2 b.2 := by
  induction j with
  | zero => simp [hr.start]
  | succ j ih =>
    rw [hr.next j hj]
    exact (hr.layer j hj).next_disjoint (ih (by omega))

/-- Each occurrence can be traced back to a parent at any earlier level. -/
theorem Run.Valid.ancestor (hr : r.Valid G s m) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ m)
    {b : Box V} (hb : b ∈ r.boxes j) :
    ∃ a ∈ r.boxes i, b.1 ⊆ a.1 ∧ b.2 ≤ a.2 := by
  induction j, hij using Nat.le_induction generalizing b with
  | base => exact ⟨b, hb, Subset.refl _, le_rfl⟩
  | succ j _ ih =>
    rw [hr.next j hj] at hb
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
    obtain ⟨a, ha, hsub, hle⟩ := (hr.layer j hj).origin hc
    obtain ⟨p, hp, hps, hpg⟩ := ih (by omega) ha
    exact ⟨p, hp, hsub.trans hps, ((hr.layer j hj).valid c hc).smaller.trans (hle.trans hpg)⟩

/-- Total order at the start of level j. -/
def Run.size (r : Run V) (j : ℕ) : ℝ := boxOrder (r.boxes j)

/-- Expanding-piece order created at level j. -/
def Run.mass (r : Run V) (j : ℕ) : ℝ := layerMass (r.children j)

def Run.charge (r : Run V) (j : ℕ) : ℝ := ∑ i ∈ range j, (r.cycles i : ℝ)

def Run.spent (r : Run V) (s : ℕ → Scale V) (j : ℕ) : ℝ := ∑ i ∈ range j, (s i).rate * r.mass i

/-- The cumulative decomposition inequality, before paying for the graph
that remains on each box at the selected stopping depth. -/
theorem Run.Valid.cost (hr : r.Valid G s m) (j : ℕ) (hj : j ≤ m) :
    (partCost G : ℝ) ≤ familyCost (r.boxes j) + r.charge j + r.spent s j := by
  induction j with
  | zero => simp [hr.start, familyCost, Run.charge, Run.spent]
  | succ j ih =>
    have hs := (hr.layer j hj).cost.2
    rw [← hr.next j hj] at hs
    have he : r.charge (j + 1) = r.charge j + r.cycles j := sum_range_succ _ _
    have hm : r.spent s (j + 1) = r.spent s j + (s j).rate * r.mass j := sum_range_succ _ _
    rw [he, hm, Run.mass]
    linarith only [hs, ih (by omega)]

theorem Run.Valid.caps (hr : r.Valid G s m) (hs : Schedule s m) (j : ℕ) (hj : j < m) :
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

theorem Run.Valid.mass_cap (hr : r.Valid G s m) (hs : Schedule s m) (j : ℕ) (hj : j < m) :
    r.mass j ≤ 1.016 * Fintype.card V := by
  have hm := (hr.layer j hj).cost.1
  rw [← hr.next j hj] at hm
  exact (Nat.cast_le.mpr hm).trans ((hr.caps hs j hj).2.1.trans
    (mul_le_mul_of_nonneg_right (by linarith only [(hs.ready j hj).unit]) (by positivity)))

/-- Pay the final low-average boxes at their actual order and bound the
total stripped cycles. This is the finish inequality for the original graph. -/
theorem Run.Valid.finish (hr : r.Valid G s m) (hs : Schedule s m) :
    (partCost G : ℝ) ≤ (0.51 + 1.016 * 27) * Fintype.card V + r.spent s m := by
  have ht := family_terminal (r.boxes m) hs.stop (hr.admitted hs m le_rfl)
  have hc := hr.cost m le_rfl
  change (familyCost (r.boxes m) : ℝ) ≤ 27 * r.size m at ht
  cases m with
  | zero =>
    have h0 : r.size 0 = Fintype.card V := by simp [Run.size, hr.start, boxOrder]
    have hz : r.charge 0 = 0 := by simp [Run.charge]
    linarith only [hc, ht, h0, hz, Nat.cast_nonneg (α := ℝ) (Fintype.card V)]
  | succ j =>
    obtain ⟨_, hsize, hcy⟩ := hr.caps hs j (by omega)
    exact total_cap (by positivity) (hs.ready j (by omega)).unit hsize hcy
      (by linarith only [hc, ht])

end EGScale

end CyclePartitionProof
