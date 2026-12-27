import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.SingleTools
-- SPDX-License-Identifier: Apache-2.0

/- Single-modulus specialization of the following Apache-2.0 modules
by Goldbach Proofs contributors
Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.BrunTypeI
-/

namespace Conjectures.Goldbach.Maynard11over21.Single
open Finset Filter Topology
open scoped BigOperators Classical
noncomputable section
variable [band : Band]

lemma sg_sum_q1q2_le_of_single_q_cutoff (a : ℤ) {Q₁ Q₂ T : ℝ}
    (hQ1 : 1 ≤ Q₁) (hQ2 : 1 ≤ Q₂) (hT : 0 < T) (g : ℕ → ℝ) (hg0 : ∀ q, 0 ≤ g q) :
    (∑ q₁ ∈ (firstDyad Q₁).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
      ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q : ℕ => Nat.Coprime q a.natAbs), g (q₁ * q₂)) ≤
    T * ((∑ q ∈ (dyadicIoc (Q₁ * Q₂)).filter (fun q : ℕ => Nat.Coprime q a.natAbs), g q) +
         (∑ q ∈ (dyadicIoc (2 * Q₁ * Q₂)).filter (fun q : ℕ => Nat.Coprime q a.natAbs), g q)) +
    (1 / T) * ((∑ q ∈ (dyadicIoc (Q₁ * Q₂)).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
                  ((q.divisors.card : ℝ) ^ 2) * g q) +
               (∑ q ∈ (dyadicIoc (2 * Q₁ * Q₂)).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
                  ((q.divisors.card : ℝ) ^ 2) * g q)) := by
  have hEach : ∀ Q : ℝ,
      (∑ q ∈ (dyadicIoc Q).filter (fun q : ℕ => Nat.Coprime q a.natAbs), (q.divisors.card : ℝ) * g q) ≤
      T * (∑ q ∈ (dyadicIoc Q).filter (fun q : ℕ => Nat.Coprime q a.natAbs), g q) +
      (1 / T) * (∑ q ∈ (dyadicIoc Q).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
        ((q.divisors.card : ℝ) ^ 2) * g q) := by
    intro Q
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun q _ => ?_
    have hAmGm : (q.divisors.card : ℝ) ≤ T + (1 / T) * ((q.divisors.card : ℝ) ^ 2) := by
      have hsq : 0 ≤ ((q.divisors.card : ℝ) - T) ^ 2 := sq_nonneg _
      have h1 : 2 * T * (q.divisors.card : ℝ) ≤ T ^ 2 + (q.divisors.card : ℝ) ^ 2 := by nlinarith only [hsq]
      have h2 : (q.divisors.card : ℝ) ≤ (T ^ 2 + (q.divisors.card : ℝ) ^ 2) / (2 * T) := by
        rw [le_div_iff₀ (by linarith)]; linarith only [h1]
      have h3 : (T ^ 2 + (q.divisors.card : ℝ) ^ 2) / (2 * T) =
          (1 / 2) * (T + (1 / T) * (q.divisors.card : ℝ) ^ 2) := by field_simp [hT.ne']
      have h4 : 0 ≤ T + (1 / T) * (q.divisors.card : ℝ) ^ 2 := by positivity
      linarith only [h2, h3, h4]
    have hMul := mul_le_mul_of_nonneg_right hAmGm (hg0 q)
    linarith only [hMul, show (T + (1 / T) * ((q.divisors.card : ℝ) ^ 2)) * g q =
      T * g q + (1 / T) * (((q.divisors.card : ℝ) ^ 2) * g q) by ring]
  have hMerge := first_pair a hQ1 hQ2 g hg0
  have h1 := hEach (Q₁ * Q₂)
  have h2 := hEach (2 * Q₁ * Q₂)
  linarith only [hMerge, h1, h2]

lemma sg_sum_q1q2_le_of_single_q_log_saving
    {a : ℤ} {B₀ A C_single C_div x Q₁ Q₂ : ℝ} {X : ℕ} {f : ℕ → ℂ}
    (hx16 : 16 ≤ x) (hQ1 : 1 ≤ Q₁) (hQ2 : 1 ≤ Q₂)
    (hSingle1 : (∑ q ∈ (dyadicIoc (Q₁ * Q₂)).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
        ‖∑ n ∈ Finset.Icc 1 X, f n * apWeightC a q n‖) ≤
      C_single * x / (Real.log x) ^ (2 * A + (2 ^ (2 * ⌈B₀⌉₊) + 40 : ℕ)))
    (hSingle2 : (∑ q ∈ (dyadicIoc (2 * Q₁ * Q₂)).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
        ‖∑ n ∈ Finset.Icc 1 X, f n * apWeightC a q n‖) ≤
      C_single * x / (Real.log x) ^ (2 * A + (2 ^ (2 * ⌈B₀⌉₊) + 40 : ℕ)))
    (hDiv1 : (∑ q ∈ (dyadicIoc (Q₁ * Q₂)).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
        ((q.divisors.card : ℝ) ^ 2) * ‖∑ n ∈ Finset.Icc 1 X, f n * apWeightC a q n‖) ≤
      C_div * x * (Real.log x) ^ (2 ^ (2 * ⌈B₀⌉₊) + 40))
    (hDiv2 : (∑ q ∈ (dyadicIoc (2 * Q₁ * Q₂)).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
        ((q.divisors.card : ℝ) ^ 2) * ‖∑ n ∈ Finset.Icc 1 X, f n * apWeightC a q n‖) ≤
      C_div * x * (Real.log x) ^ (2 ^ (2 * ⌈B₀⌉₊) + 40)) :
    (∑ q₁ ∈ (firstDyad Q₁).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
      ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
        ‖∑ n ∈ Finset.Icc 1 X, f n * apWeightC a (q₁ * q₂) n‖) ≤
    2 * (C_single + C_div) * x / (Real.log x) ^ A := by
  let D : ℕ := 2 ^ (2 * ⌈B₀⌉₊) + 40
  have hlogPos : 0 < Real.log x := Real.log_pos (by linarith)
  let T : ℝ := (Real.log x) ^ (A + (D : ℝ))
  have hTpos : 0 < T := Real.rpow_pos_of_pos hlogPos _
  have hCut := sg_sum_q1q2_le_of_single_q_cutoff a hQ1 hQ2 hTpos
    (fun q => ‖∑ n ∈ Finset.Icc 1 X, f n * apWeightC a q n‖) (fun _ => norm_nonneg _)
  have hTerm1 : T * ((∑ q ∈ (dyadicIoc (Q₁ * Q₂)).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
        ‖∑ n ∈ Finset.Icc 1 X, f n * apWeightC a q n‖) +
      (∑ q ∈ (dyadicIoc (2 * Q₁ * Q₂)).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
        ‖∑ n ∈ Finset.Icc 1 X, f n * apWeightC a q n‖)) ≤
      2 * C_single * x / (Real.log x) ^ A := by
    calc
      _ ≤ T * (C_single * x / (Real.log x) ^ (2 * A + (D : ℝ)) +
               C_single * x / (Real.log x) ^ (2 * A + (D : ℝ))) :=
        mul_le_mul_of_nonneg_left (add_le_add hSingle1 hSingle2) hTpos.le
      _ = 2 * C_single * x / (Real.log x) ^ A := by
        dsimp [T]
        rw [show 2 * A + (D : ℝ) = (A + (D : ℝ)) + A by ring, Real.rpow_add hlogPos (A + (D : ℝ)) A]
        field_simp [(Real.rpow_pos_of_pos hlogPos (A + (D : ℝ))).ne', (Real.rpow_pos_of_pos hlogPos A).ne']
        ring
  have hTerm2 : (1 / T) * ((∑ q ∈ (dyadicIoc (Q₁ * Q₂)).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
        ((q.divisors.card : ℝ) ^ 2) * ‖∑ n ∈ Finset.Icc 1 X, f n * apWeightC a q n‖) +
      (∑ q ∈ (dyadicIoc (2 * Q₁ * Q₂)).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
        ((q.divisors.card : ℝ) ^ 2) * ‖∑ n ∈ Finset.Icc 1 X, f n * apWeightC a q n‖)) ≤
      2 * C_div * x / (Real.log x) ^ A := by
    calc
      _ ≤ (1 / T) * (C_div * x * (Real.log x) ^ D + C_div * x * (Real.log x) ^ D) :=
        mul_le_mul_of_nonneg_left (add_le_add hDiv1 hDiv2) (by positivity)
      _ = 2 * C_div * x / (Real.log x) ^ A := by
        dsimp [T]
        rw [Real.rpow_add hlogPos A (D : ℝ), Real.rpow_natCast]
        field_simp [(Real.rpow_pos_of_pos hlogPos A).ne', (pow_pos hlogPos D).ne']
        ring
  linarith only [hCut, hTerm1, hTerm2, show
    2 * C_single * x / (Real.log x) ^ A + 2 * C_div * x / (Real.log x) ^ A =
    2 * (C_single + C_div) * x / (Real.log x) ^ A by ring]

end
end Conjectures.Goldbach.Maynard11over21.Single
