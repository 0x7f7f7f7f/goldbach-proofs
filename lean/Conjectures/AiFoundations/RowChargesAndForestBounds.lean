import Mathlib

theorem Conjectures.AiFoundations.RowChargesAndForestBounds : (by
  classical
  exact ∀ (Ω V X : Type) [Fintype Ω] [Fintype V] [Fintype X] [DecidableEq X]
    (p : Ω → ℝ) (x : Ω → V → X) (a : Ω → V → ℝ) (W : V → X → ℝ)
    (parent : V → V) (d : V → ℕ),
    (∀ w v, 0 ≤ a w v) → (∀ w, ∑ v, a w v ≤ p w) →
    (∀ v t, W v t ≤ ∑ w, if x w v = t then a w v else 0) →
    ∀ B : V → X → Prop,
    let E := fun w v => B v (x w v)
    let U := ∑ w, if ∃ v, E w v then p w else 0
    let A := ∑ v, ∑ t, if B v t then W v t else 0
    let T := ∑ v, ∑ w, if E w v then p w else 0
    let I := ∑ v, ∑ w, if E w v ∧ d (parent v) < d v ∧ E w (parent v) then p w else 0
    A ≤ U ∧ U ≤ T - I) := by
  classical
  intro Ω V X instΩ instV instX decX p x a W parent d ha hp hw B E U A T I
  have hn (w : Ω) : 0 ≤ p w := (Finset.sum_nonneg fun v _ => ha w v).trans (hp w)
  constructor
  · have hv (v : V) :
        (∑ t, if B v t then W v t else 0) ≤ ∑ w, if E w v then a w v else 0 := by
      calc
        _ ≤ ∑ t, ∑ w, if x w v = t then (if B v t then a w v else 0) else 0 := by
          apply Finset.sum_le_sum
          intro t _
          by_cases h : B v t
          · simpa only [h, ite_true] using hw v t
          · simp [h]
        _ = _ := by
          rw [Finset.sum_comm]
          simp [Finset.sum_ite_eq, E]
    refine (Finset.sum_le_sum (fun v _ => hv v)).trans ?_
    rw [Finset.sum_comm]
    unfold U
    apply Finset.sum_le_sum
    intro w _
    split
    next =>
      refine le_trans (Finset.sum_le_sum ?_) (hp w)
      intro v _
      split
      · exact le_rfl
      · exact ha w v
    next h =>
      have h' (v : V) : ¬ E w v := fun hv' => h ⟨v, hv'⟩
      simp [h']
  · let D := fun w v => (if E w v then p w else 0) -
      (if E w v ∧ d (parent v) < d v ∧ E w (parent v) then p w else 0)
    have hd (w : Ω) (v : V) : 0 ≤ D w v := by
      unfold D
      split
      next h =>
        split
        · exact sub_nonneg.mpr le_rfl
        · exact sub_nonneg.mpr (hn w)
      next h => simp [h]
    have heq : T - I = ∑ w, ∑ v, D w v := by
      rw [Finset.sum_comm]
      simp only [D, Finset.sum_sub_distrib, T, I]
    rw [heq]
    unfold U
    apply Finset.sum_le_sum
    intro w _
    split
    next h =>
      obtain ⟨z, hz⟩ := h
      obtain ⟨v, hv, hm⟩ := Finset.exists_min_image (Finset.univ.filter (E w)) d
        ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩⟩
      have hv' := (Finset.mem_filter.mp hv).2
      have hno : ¬ (E w v ∧ d (parent v) < d v ∧ E w (parent v)) := by
        rintro ⟨_, hlt, hpar⟩
        exact (not_lt_of_ge (hm (parent v)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpar⟩))) hlt
      have he : D w v = p w := by
        unfold D
        rw [ite_eq_left hv', ite_eq_right hno, sub_zero]
      exact he.symm.le.trans (Finset.single_le_sum (fun u _ => hd w u) (Finset.mem_univ v))
    next => exact Finset.sum_nonneg fun v _ => hd w v

