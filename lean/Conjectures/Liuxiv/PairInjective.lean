import Mathlib.Data.Nat.Choose.Sum


theorem Conjectures.Liuxiv.PairInjective : (by
  classical
  exact ∀ c b : ℕ → ℕ, (∀ l : ℕ, (∑ j ∈ Finset.range (l + 1), l.choose j * c (l - j)) = (∑ j ∈ Finset.range (l + 1), l.choose j * b (l - j))) → c = b) := by
  intro c b h
  funext l
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    have a := h l
    rw [Finset.sum_range_succ', Finset.sum_range_succ', Nat.choose_zero_right,
      Nat.sub_zero, one_mul, one_mul] at a
    have e : (∑ j ∈ Finset.range l, l.choose (j+1) * c (l-(j+1))) =
        ∑ j ∈ Finset.range l, l.choose (j+1) * b (l-(j+1)) := by
      refine Finset.sum_congr rfl ?_
      intro j hj
      have hj' := Finset.mem_range.mp hj
      rw [ih (l-(j+1)) (by omega)]
    rw [e] at a
    exact Nat.add_left_cancel a
