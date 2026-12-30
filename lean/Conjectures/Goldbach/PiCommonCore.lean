import Mathlib

open ArithmeticFunction in
theorem Conjectures.Goldbach.PiCommonCore : (by
  classical
  exact
    ∀ (u v a b : ℕ), Squarefree (u*a) → Squarefree (u*b) →
    Squarefree (v*a) → Squarefree (v*b) →
    let μ := fun d : ℕ => ArithmeticFunction.moebius d
    μ (u*a) * μ (u*b) = μ (v*a) * μ (v*b)) := by
  intro u v a b hua hub hva hvb μ
  have core (x : ℕ) (ha : Squarefree (x*a)) (hb : Squarefree (x*b)) :
      μ (x*a) * μ (x*b) = μ a * μ b := by
    have cop (y : ℕ) (h : Squarefree (x*y)) : x.gcd y = 1 :=
      Nat.isUnit_iff.mp (h _ (mul_dvd_mul (Nat.gcd_dvd_left x y) (Nat.gcd_dvd_right x y)))
    have hx := (Nat.squarefree_mul (cop a ha)).mp ha
    unfold μ
    rw [isMultiplicative_moebius.map_mul_of_coprime (cop a ha),
      isMultiplicative_moebius.map_mul_of_coprime (cop b hb),mul_mul_mul_comm,
      ← sq,moebius_sq,ite_eq_left hx.1,one_mul]
  exact (core u hua hub).trans (core v hva hvb).symm
