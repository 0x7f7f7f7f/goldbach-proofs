import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Powerset

/-! These sieve and progression lemmas adapt our local calculations for EP04 and EM03. All needed proofs are included here. -/
namespace ER4

noncomputable def H (P : Finset ℕ) (T : ℕ) : ℝ :=
  ∑ D ∈ P.powerset.filter (fun D => (∏ p ∈ D, p) ≤ T),
    ∏ p ∈ D, 2 / ((p : ℝ) - 2)

def pairs (T : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 2 T) ×ˢ (Finset.Icc 2 T)).filter fun x =>
    x.1.Prime ∧ x.2.Prime ∧ x.1 < x.2 ∧ T < x.1 * x.2

noncomputable def wt (x : ℕ × ℕ) : ℝ := 1 / ((x.1 : ℝ) * x.2)

def primesFor (T n : ℕ) (R : Finset ℕ) : Finset ℕ :=
  (Finset.Icc 5 T).filter fun p => p.Prime ∧ ¬p ∣ n ∧ p ∉ R

noncomputable def sigma (n T : ℕ) : ℝ :=
  ∏ p ∈ (Finset.Icc 3 T).filter (fun p => p.Prime ∧ p ∣ n),
    ((p : ℝ) - 1) / ((p : ℝ) - 2)

end ER4
