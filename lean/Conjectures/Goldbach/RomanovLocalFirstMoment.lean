import Mathlib

theorem Conjectures.Goldbach.RomanovLocalFirstMoment : (by
  classical
  exact let R := fun n : ℕ => ((Finset.Icc 1 (Nat.log 2 n)).filter (fun e => Nat.Prime (n - 2 ^ e))).card
    ∀ X H : ℕ,
      ((∑ n ∈ Finset.Ico X (X + H), R n) =
        ((Finset.Ico X (X + H)).sigma
          (fun n => (Finset.Icc 1 (Nat.log 2 n)).filter
            (fun e => Nat.Prime (n - 2 ^ e)))).card ∧
        ((Finset.Ico X (X + H)).filter (fun n => Odd n ∧ R n = 1)).card ≤
          ∑ n ∈ Finset.Ico X (X + H), R n)) := by
  intro R X H
  constructor
  · rw [Finset.card_sigma]
  · rw [Finset.card_filter]
    apply Finset.sum_le_sum
    intro n hn
    by_cases h : Odd n ∧ R n = 1
    · simp [h]
    · simp [h]
