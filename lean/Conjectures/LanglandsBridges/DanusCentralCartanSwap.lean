import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

theorem Conjectures.LanglandsBridges.DanusCentralCartanSwap : (by
  classical
  exact
    ∀ (A : Type) [AddCommGroup A] (w : Fin 6 → A),
      ((w 2 = 2 • w 3 ∧ w 4 = 2 • w 5 ∧ w 0 = 3 • w 3 ∧ w 0 = 3 • w 5 ∧
        2 • w 1 = w 0 ∧ 2 • w 0 = w 1 + w 2 + w 4) ↔
       (∃! f : ZMod 3 →+ A, w 0 = 0 ∧ w 1 = 0 ∧ w 2 = -f 1 ∧ w 3 = f 1 ∧
          w 4 = f 1 ∧ w 5 = -f 1))) := by
  classical
  intro A _ w
  constructor
  · rintro ⟨h2, h4, h03, h05, h1, hsum⟩
    have h6 : 3 • (2 • w 0) = 3 • (w 1 + w 2 + w 4) := congrArg (3 • ·) hsum
    have hw1 : w 1 = 0 := by
      have h0eq : 2 • w 0 = 3 • w 1 := by
        have ha : 3 • (2 • w 0) = 3 • w 1 + 4 • w 0 := by
          rw [h6, h2, h4]
          have c1 : 3 • (2 • w 3) = 2 • w 0 := by rw [h03]; abel
          have c2 : 3 • (2 • w 5) = 2 • w 0 := by rw [h05]; abel
          calc 3 • (w 1 + 2 • w 3 + 2 • w 5)
              = 3 • w 1 + 3 • (2 • w 3) + 3 • (2 • w 5) := by abel
            _ = 3 • w 1 + 2 • w 0 + 2 • w 0 := by rw [c1, c2]
            _ = 3 • w 1 + 4 • w 0 := by abel
        have hb : 3 • (2 • w 0) = 2 • w 0 + 4 • w 0 := by abel
        rw [hb] at ha
        exact add_right_cancel ha
      have h41 : 4 • w 1 = 3 • w 1 := by
        calc 4 • w 1 = 2 • (2 • w 1) := by abel
          _ = 2 • w 0 := by rw [h1]
          _ = 3 • w 1 := h0eq
      have h41' : w 1 + 3 • w 1 = 0 + 3 • w 1 := by
        calc w 1 + 3 • w 1 = 4 • w 1 := by abel
          _ = 3 • w 1 := h41
          _ = 0 + 3 • w 1 := by abel
      exact add_right_cancel h41'
    have hw0 : w 0 = 0 := by rw [← h1, hw1]; abel
    have h33 : 3 • w 3 = 0 := by rw [← h03, hw0]
    have h35 : 3 • w 5 = 0 := by rw [← h05, hw0]
    have hw2 : w 2 = -w 3 := by
      have : w 2 + w 3 = 0 := by
        calc w 2 + w 3 = 2 • w 3 + w 3 := by rw [h2]
          _ = 3 • w 3 := by abel
          _ = 0 := h33
      exact eq_neg_of_add_eq_zero_left this
    have hw4' : w 4 = -w 5 := by
      have : w 4 + w 5 = 0 := by
        calc w 4 + w 5 = 2 • w 5 + w 5 := by rw [h4]
          _ = 3 • w 5 := by abel
          _ = 0 := h35
      exact eq_neg_of_add_eq_zero_left this
    have hw5 : w 5 = -w 3 := by
      have : w 2 + w 4 = 0 := by
        have := hsum
        rw [hw0, hw1] at this
        simpa using this.symm
      rw [hw2, hw4'] at this
      have : -(w 3 + w 5) = 0 := by abel_nf at this ⊢; exact this
      have h35' : w 3 + w 5 = 0 := neg_eq_zero.mp this
      exact eq_neg_of_add_eq_zero_right h35'
    have hw4 : w 4 = w 3 := by rw [hw4', hw5, neg_neg]
    let f : ZMod 3 →+ A :=
      { toFun := fun x => x.val • w 3
        map_zero' := by change (0 : ℕ) • w 3 = 0; simp
        map_add' := fun x y => by
          have h43 : 4 • w 3 = w 3 := by
            calc 4 • w 3 = w 3 + 3 • w 3 := by abel
              _ = w 3 := by rw [h33, add_zero]
          fin_cases x <;> fin_cases y
          · change 0 • w 3 = 0 • w 3 + 0 • w 3; simp
          · change 1 • w 3 = 0 • w 3 + 1 • w 3; abel
          · change 2 • w 3 = 0 • w 3 + 2 • w 3; abel
          · change 1 • w 3 = 1 • w 3 + 0 • w 3; abel
          · change 2 • w 3 = 1 • w 3 + 1 • w 3; abel
          · change 0 • w 3 = 1 • w 3 + 2 • w 3; rw [show 1 • w 3 + 2 • w 3 = 3 • w 3 by abel, h33, zero_nsmul]
          · change 2 • w 3 = 2 • w 3 + 0 • w 3; abel
          · change 0 • w 3 = 2 • w 3 + 1 • w 3; rw [show 2 • w 3 + 1 • w 3 = 3 • w 3 by abel, h33, zero_nsmul]
          · change 1 • w 3 = 2 • w 3 + 2 • w 3; rw [show 2 • w 3 + 2 • w 3 = 4 • w 3 by abel, h43]; abel }
    have hf1 : f 1 = w 3 := by change (1 : ℕ) • w 3 = w 3; exact one_nsmul _
    refine ⟨f, ⟨hw0, hw1, by rw [hf1]; exact hw2, hf1.symm, by rw [hf1]; exact hw4, by rw [hf1]; exact hw5⟩, ?_⟩
    intro g ⟨_, _, _, hg3, _, _⟩
    have hg1 : g 1 = w 3 := hg3.symm
    ext x
    fin_cases x
    · change g 0 = (0 : ℕ) • w 3; simp
    · change g 1 = (1 : ℕ) • w 3; rw [hg1, one_nsmul]
    · change g (1 + 1) = (2 : ℕ) • w 3
      rw [map_add, hg1]; abel
  · rintro ⟨f, ⟨hw0, hw1, hw2, hw3, hw4, hw5⟩, _⟩
    have h3f : 3 • f 1 = 0 := by
      have h3 : (1 : ZMod 3) + 1 + 1 = 0 := by decide
      calc 3 • f 1 = f 1 + f 1 + f 1 := by abel
        _ = f (1 + 1 + 1) := by rw [map_add, map_add]
        _ = f 0 := by rw [h3]
        _ = 0 := map_zero f
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hw2, hw3]; apply eq_of_sub_eq_zero; calc -f 1 - 2 • f 1 = -(3 • f 1) := by abel
        _ = 0 := by rw [h3f, neg_zero]
    · rw [hw4, hw5]; apply eq_of_sub_eq_zero; calc f 1 - 2 • (-f 1) = 3 • f 1 := by abel
        _ = 0 := h3f
    · rw [hw0, hw3, h3f]
    · rw [hw0, hw5]; calc (0 : A) = -(3 • f 1) := by rw [h3f, neg_zero]
        _ = 3 • (-f 1) := by abel
    · rw [hw1, hw0]; abel
    · rw [hw0, hw1, hw2, hw4]; abel
