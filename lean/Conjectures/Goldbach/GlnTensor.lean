import Mathlib.Tactic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.ArithmeticFunction.Liouville

theorem Conjectures.Goldbach.GlnTensor : (by
  classical
  exact ∀ (N d k : ℕ) (z : ℕ → Fin d → ℂ) (w : ℕ → ℝ) (M E : ℝ),
    (∀ i j, ‖(∑ p ∈ ((Finset.range (N + 1)).filter Nat.Prime), (w p : ℂ) * (z p i * star (z p j)) ^ k) -
      (if i = j then (M : ℂ) else 0)‖ ≤ E) →
    |(∑ p ∈ ((Finset.range (N + 1)).filter Nat.Prime), w p * ‖∑ i, z p i ^ k‖^2) - d * M| ≤ (d : ℝ)^2 * E) := by
  intro N d k z w M E h
  have h1 : ∀ p, ((‖∑ i, z p i ^ k‖^2 : ℝ) : ℂ) = ∑ i : Fin d, ∑ j : Fin d, (z p i * star (z p j)) ^ k := by
    intro p
    simp_rw [mul_pow, ← star_pow, ← Finset.mul_sum, ← Finset.sum_mul, ← star_sum]
    generalize ∑ i, z p i ^ k = S
    change _ = S * (starRingEnd ℂ) S
    first
    | (rw [Complex.mul_conj, Complex.normSq_eq_norm_sq])
    | (rw [Complex.mul_conj']; push_cast; ring)
    | simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.sq_norm]
  have hA : (∑ p ∈ ((Finset.range (N + 1)).filter Nat.Prime), ((w p * ‖∑ i, z p i ^ k‖^2 : ℝ) : ℂ)) =
      ∑ i : Fin d, ∑ j : Fin d, ∑ p ∈ ((Finset.range (N + 1)).filter Nat.Prime), (w p : ℂ) * (z p i * star (z p j)) ^ k := by
    simp_rw [Complex.ofReal_mul, h1, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
  have hM : ∑ i : Fin d, ∑ j : Fin d, (if i = j then (M : ℂ) else 0) = (d : ℂ) * M := by
    simp [Finset.sum_ite_eq]
  have key : (((∑ p ∈ ((Finset.range (N + 1)).filter Nat.Prime), w p * ‖∑ i, z p i ^ k‖^2) - d * M : ℝ) : ℂ) =
      ∑ i : Fin d, ∑ j : Fin d, ((∑ p ∈ ((Finset.range (N + 1)).filter Nat.Prime), (w p : ℂ) * (z p i * star (z p j)) ^ k) -
      (if i = j then (M : ℂ) else 0)) := by
    rw [Complex.ofReal_sub, Complex.ofReal_sum, hA]
    simp_rw [Finset.sum_sub_distrib]
    (rw [hM]; push_cast) <;> ring
  rw [← Real.norm_eq_abs, ← Complex.norm_real, key]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => h i j)).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  nlinarith
