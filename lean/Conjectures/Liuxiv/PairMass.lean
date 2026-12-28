import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset


theorem Conjectures.Liuxiv.PairMass : (by
  classical
  exact ∀ l d : ℕ, ((Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℕ) ^ l).coeff (l + d) ≤ 3 ^ l) := by
  intro l d
  let p := (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℕ) ^ l
  change p.coeff (l+d) ≤ _
  have h : p.eval 1 = 3 ^ l := by
    simp [p]
  rw [← h, Polynomial.eval_eq_sum, Polynomial.sum_def]
  simp only [one_pow, mul_one]
  by_cases hn : l+d ∈ p.support
  · exact Finset.single_le_sum (f := fun j => p.coeff j) (fun _ _ => Nat.zero_le _) hn
  · rw [Polynomial.notMem_support_iff.mp hn]
    exact Nat.zero_le _
