import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Basic weights for an upper-bound sieve of dimension four. -/

open Finset

namespace HD04.FourSieve

noncomputable def W (n : ℕ) : ℝ :=
  ∏ p ∈ n.primeFactors, (1 + 30 / (p : ℝ))

noncomputable def C : ℝ := Real.exp 30 + 128 ^ 4

theorem one_le_C : 1 ≤ C := by
  unfold C
  linarith [Real.exp_pos 30]

theorem one_le_W (n : ℕ) : 1 ≤ W n := by
  apply Finset.one_le_prod₀
  intro p _
  exact le_add_of_nonneg_right (by positivity)

theorem W_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    W (a * b) ≤ W a * W b := by
  unfold W
  rw [Nat.primeFactors_mul ha.ne' hb.ne', ← Finset.prod_union_inter]
  refine le_mul_of_one_le_right (prod_nonneg (fun _ _ => by positivity)) ?_
  apply Finset.one_le_prod₀
  intro p _
  exact le_add_of_nonneg_right (by positivity)

theorem W_prime {p : ℕ} (hp : p.Prime) : W p ≤ 32 := by
  have h : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  rw [W, hp.primeFactors, prod_singleton]
  have h' : 30 / (p : ℝ) ≤ 31 :=
    (div_le_iff₀ (by linarith : (0 : ℝ) < p)).mpr (by linarith)
  linarith

def primes (Y N : ℕ) : Finset ℕ :=
  (Icc 9 Y).filter fun p => p.Prime ∧ ¬ p ∣ N

noncomputable def w (c : ℝ) (p : ℕ) : ℝ := c / ((p : ℝ) - c)

noncomputable def H (c : ℝ) (P : Finset ℕ) (T : ℕ) : ℝ :=
  ∑ D ∈ P.powerset.filter (fun D => (∏ p ∈ D, p) ≤ T), ∏ p ∈ D, w c p

end HD04.FourSieve
