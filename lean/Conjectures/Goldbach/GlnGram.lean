import Mathlib

open Finset in
private lemma gramAux {d : ℕ} (s : Finset ℕ) (a : Fin d → ℕ → ℝ) (c : Fin d → ℝ)
    (M E : ℝ) (h : ∀ i j, |(∑ p ∈ s, a i p * a j p) - (if i = j then M else 0)| ≤ E) :
    |(∑ p ∈ s, (∑ i, c i * a i p)^2) - M * ∑ i, c i ^ 2| ≤ E * (∑ i, |c i|)^2 := by
  have expand (p : ℕ) : (∑ i, c i * a i p)^2 =
      ∑ i, ∑ j, (c i * c j) * (a i p * a j p) := by
    rw [sq,Finset.sum_mul]
    exact sum_congr rfl fun i _ => by
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by ring
  have he : (∑ p ∈ s, (∑ i, c i * a i p)^2) =
      ∑ i, ∑ j, (c i * c j) * (∑ p ∈ s, a i p * a j p) := by
    simp only [expand,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_comm
  have diag : M * ∑ i, c i^2 =
      ∑ i, ∑ j, (c i * c j) * (if i = j then M else 0) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    simp only [mul_ite,mul_zero,sum_ite_eq,mem_univ,ite_true]
    ring
  have hb : E * (∑ i, |c i|)^2 = ∑ i, ∑ j, |c i * c j| * E := by
    rw [sq,mul_comm,Finset.sum_mul,Finset.sum_mul]
    simp only [abs_mul,mul_sum,Finset.sum_mul]
  rw [he,diag,hb,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i _
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro j _
  rw [← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (h i j) (abs_nonneg _)

theorem Conjectures.Goldbach.GlnGram : (by
  classical
  exact ∀ (N d : ℕ) (a : Fin d → ℕ → ℝ) (c : Fin d → ℝ) (M E : ℝ),
    (∀ i j, |(∑ p ∈ ((Finset.range (N + 1)).filter Nat.Prime), a i p * a j p) - (if i = j then M else 0)| ≤ E) →
    |(∑ p ∈ ((Finset.range (N + 1)).filter Nat.Prime), (∑ i, c i * a i p)^2) - M * ∑ i, (c i)^2| ≤ E * (∑ i, |c i|)^2) := by
  intro N d a c M E h
  exact gramAux _ a c M E h
