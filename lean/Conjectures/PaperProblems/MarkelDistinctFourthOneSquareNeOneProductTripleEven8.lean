import Mathlib
import Conjectures.PaperProblems.MarkelDistinctFourthOneNonSelfInvProductTripleEven8

theorem Conjectures.PaperProblems.MarkelDistinctFourthOneSquareNeOneProductTripleEven8 : (∀ (G : Type) [Group G] [Fintype G] [Nontrivial G], (∀ c d : ConjClasses G, Nat.card c.carrier = Nat.card d.carrier → c = d) → Even (Nat.card {p : G × G × G // p.1 ^ 4 = 1 ∧ p.2.1 ^ 2 ≠ 1 ∧ p.2.2 = p.1 * p.2.1}) ∧ 8 ≤ Nat.card {p : G × G × G // p.1 ^ 4 = 1 ∧ p.2.1 ^ 2 ≠ 1 ∧ p.2.2 = p.1 * p.2.1}) := by
  intro G _ _ _ h
  simpa only [ne_eq, inv_eq_iff_mul_eq_one, pow_two] using
    Conjectures.PaperProblems.MarkelDistinctFourthOneNonSelfInvProductTripleEven8 G h
