import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.Decomposition
-- SPDX-License-Identifier: Apache-2.0

/- Single-modulus version of the dyadic prime decomposition. The exponents in
the Maynard bounds have positive margins with the first scale equal to one.
We use the actual first factor 1. The original dyad at this scale contains 2.
-/
namespace Conjectures.Goldbach.Maynard11over21.Single
open Finset Filter Topology
open scoped BigOperators Classical
noncomputable section

class Band where
  radius : ℝ
  pos : 0 < radius
  small : radius ≤ 1 / 1000000

variable [band : Band]

def Wide (x ε Q₁ Q₂ : ℝ) : Prop :=
  1 ≤ Q₁ ∧ 1 ≤ Q₂ ∧ Q₁ = 1 ∧
  (ε ≤ Band.radius ∧ Q₂ ≤ x ^ (1/2 + Band.radius)) ∧
  Q₁ ^ 20 * Q₂ ^ 19 < x ^ (10 - 100 * ε)

def firstDyad (Q : ℝ) := if Q = 1 then ({1} : Finset ℕ) else dyadicIoc Q

lemma first_one : firstDyad 1 = {1} := by simp [firstDyad]

lemma half_one : dyadicIoc (1/2) = {1} := by
  rw [dyadicIoc, show ⌊(1:ℝ)/2⌋₊ = 0 by norm_num, show ⌊2*((1:ℝ)/2)⌋₊ = 1 by norm_num]
  ext n
  simp only [mem_Ioc, mem_singleton]
  omega

lemma first_card (a : ℤ) (Q : ℝ) (hQ : 1 ≤ Q) :
    (((firstDyad Q).filter (fun q => Nat.Coprime q a.natAbs)).card : ℝ) ≤ 2 * Q := by
  apply le_trans (Nat.cast_le.mpr (Finset.card_filter_le _ _))
  unfold firstDyad
  split
  · rw [card_singleton, Nat.cast_one]; linarith
  · have hh : (dyadicIoc Q).card ≤ ⌊2 * Q⌋₊ := by rw [dyadicIoc,Nat.card_Ioc]; omega
    exact (Nat.cast_le.mpr hh).trans (Nat.floor_le (by linarith))

lemma first_pair (a : ℤ) {Q₁ Q₂ : ℝ} (hQ1 : 1 ≤ Q₁) (hQ2 : 1 ≤ Q₂)
    (g : ℕ → ℝ) (hg0 : ∀ q, 0 ≤ g q) :
    (∑ q₁ ∈ (firstDyad Q₁).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
      ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q : ℕ => Nat.Coprime q a.natAbs), g (q₁ * q₂)) ≤
    (∑ q ∈ (dyadicIoc (Q₁ * Q₂)).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
      (q.divisors.card : ℝ) * g q) +
    (∑ q ∈ (dyadicIoc (2 * Q₁ * Q₂)).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
      (q.divisors.card : ℝ) * g q) := by
  by_cases h : Q₁ = 1
  · subst Q₁
    have hv : (firstDyad 1).filter (fun q => Nat.Coprime q a.natAbs) = {1} := by
      ext n
      rw [first_one, mem_filter, mem_singleton]
      exact ⟨fun h => h.1, fun h => ⟨h, by rw [h]; simp⟩⟩
    rw [hv, sum_singleton]
    simp only [one_mul]
    refine le_add_of_le_of_nonneg (Finset.sum_le_sum fun q hq => ?_)
      (sum_nonneg fun q _ => mul_nonneg (Nat.cast_nonneg _) (hg0 q))
    have hq0 : 0 < q := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp (mem_filter.mp hq).1).1
    exact le_mul_of_one_le_left (hg0 q) (by exact_mod_cast
      (Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, hq0.ne'⟩⟩))
  · simpa only [firstDyad, ite_eq_right h] using q1q2_sum_le_two_dyadic_single_q a hQ1 hQ2 g hg0

end
end Conjectures.Goldbach.Maynard11over21.Single
