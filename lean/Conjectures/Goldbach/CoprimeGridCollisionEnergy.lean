import Mathlib.Tactic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.ArithmeticFunction.Liouville

theorem Conjectures.Goldbach.CoprimeGridCollisionEnergy : (by
  classical
  exact ∀ (d e : ℤ) (s : Finset (ℤ × ℤ)) (t : Finset ℤ) (w : ℤ × ℤ → ℝ),
    IsCoprime e d → e ≠ 0 → (∀ p ∈ s, d*p.1+e*p.2 ∈ t) →
    let step := fun (p q : ℤ × ℤ) (k : ℤ) => p.1-q.1 = e*k ∧ q.2-p.2 = d*k
    (∑ n ∈ t, (∑ p ∈ s, if n=d*p.1+e*p.2 then w p else 0)^2) =
      ∑ p ∈ s, ∑ q ∈ s, if ∃! k, step p q k then w p*w q else 0) := by
  classical
  intro d e s t w hc he ht
  dsimp only
  simp only [sq, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q hq => ?_
  have key : (d*p.1+e*p.2 = d*q.1+e*q.2) ↔ ∃! k, p.1-q.1 = e*k ∧ q.2-p.2 = d*k := by
    constructor
    · intro h
      have h1 : e ∣ p.1 - q.1 := hc.dvd_of_dvd_mul_left ⟨q.2-p.2, by linear_combination h⟩
      obtain ⟨k, hk⟩ := h1
      refine ⟨k, ⟨hk, ?_⟩, fun j hj => ?_⟩
      · apply mul_left_cancel₀ he
        linear_combination -h + d*hk
      · apply mul_left_cancel₀ he
        linear_combination hk - hj.1
    · rintro ⟨k, ⟨h1, h2⟩, -⟩
      linear_combination d*h1 - e*h2
  rw [← key]
  simp only [ite_mul, zero_mul, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq', if_pos (ht q hq)]
  by_cases h : d*p.1+e*p.2 = d*q.1+e*q.2
  · simp [h]
  · simp [h, Ne.symm h]
