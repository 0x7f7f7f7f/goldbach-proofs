import Mathlib

theorem Conjectures.LanglandsBridges.DanusMinimalCorootSum : (by
  classical
  exact
    ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
      (R : Set V) (x : V),
      (∀ a ∈ R, ∀ b ∈ R, inner ℝ a b < 0 → a + b = 0 ∨ a + b ∈ R) →
      x ≠ 0 →
      (∃ l : List V, (∀ a ∈ l, a ∈ R) ∧ l.sum = x) →
      ∃ a ∈ R, a ≠ 0 ∧ ‖a‖^2 ≤ inner ℝ a x) := by
  classical
  rintro V _ _ R x h hx ⟨l, hl, he⟩
  induction l using WellFounded.induction (measure (fun l : List V => l.length)).wf with
  | h l ih =>
    cases l with
    | nil => exact (hx (by simpa using he.symm)).elim
    | cons a l =>
      rw [List.sum_cons] at he
      have ha := hl a (by simp)
      have hl' : ∀ b ∈ l, b ∈ R := fun b hb => hl b (by simp [hb])
      by_cases hz : a = 0
      · exact ih l (by change l.length < (a :: l).length; simp) hl' (by simpa [hz] using he)
      by_cases neg : ∃ b ∈ l, inner ℝ a b < 0
      · obtain ⟨b,hb,hn⟩ := neg
        have hb' := hl' b hb
        obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp hb
        simp only [List.sum_append, List.sum_cons] at he
        simp only [List.mem_append, List.mem_cons, or_imp, forall_and] at hl'
        rcases h a ha b hb' hn with e | e
        · apply ih (s ++ t)
          · change (s ++ t).length < (a :: (s ++ b :: t)).length
            simp
          · simp only [List.mem_append, or_imp, forall_and]
            aesop
          · rw [List.sum_append, ← he]
            linear_combination (norm := module) -e
        · apply ih ((a+b) :: (s ++ t))
          · change ((a+b) :: (s ++ t)).length < (a :: (s ++ b :: t)).length
            simp
          · simp only [List.mem_cons, List.mem_append, or_imp, forall_and]
            aesop
          · rw [List.sum_cons, List.sum_append, ← he]
            abel
      · push Not at neg
        have aux (u : List V) (hh : ∀ b ∈ u, 0 ≤ inner ℝ a b) : 0 ≤ inner ℝ a u.sum := by
          induction u with
          | nil => simp
          | cons b u hu =>
            rw [List.sum_cons, inner_add_right]
            exact add_nonneg (hh b (by simp)) (hu fun c hc => hh c (by simp [hc]))
        refine ⟨a,ha,hz,?_⟩
        rw [← he, inner_add_right, real_inner_self_eq_norm_sq]
        exact le_add_of_nonneg_right (aux l neg)
