import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.SinglePsi
import Conjectures.Goldbach.Bfi1987FixedResidueAverageBeyondSqrtLogPower.SingleEngines
-- SPDX-License-Identifier: Apache-2.0

noncomputable section
namespace Conjectures.Goldbach.Maynard11over21.Single
open Finset Filter Topology
open scoped BigOperators Classical

def Frozen : Prop := (
letI := Classical.propDecidable;
∀ (a : ℤ) (A B : ℝ), a ≠ 0 → 0 < A → 0 < B →
  ∃ (C : ℝ), 0 < C ∧
    ∀ (X : ℕ), 3 ≤ X →
      ∑ q ∈ (Finset.Icc 1 ⌊((X : ℝ) ^ ((1 : ℝ) / 2)) * ((Real.log (X : ℝ)) ^ B)⌋₊).filter
          (fun q : ℕ => Nat.Coprime q a.natAbs),
        |(∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => ((q : ℤ) ∣ ((n : ℤ) - a))),
            ArithmeticFunction.vonMangoldt n) -
         (1 / (Nat.totient q : ℝ)) *
           (∑ n ∈ (Finset.Icc 1 X).filter (fun n : ℕ => Nat.Coprime n q),
             ArithmeticFunction.vonMangoldt n)| ≤
        C * (X : ℝ) / ((Real.log (X : ℝ)) ^ A)
)

lemma include_finite_part (F : ℕ → ℝ) {A C : ℝ} (hC : 0 < C)
    (h : ∀ᶠ X : ℕ in atTop, F X ≤ C*X/(Real.log (X:ℝ))^A) :
    ∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 3 ≤ X → F X ≤ c*X/(Real.log (X:ℝ))^A := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  let c := ∑ n ∈ range N, |F n * (Real.log (n:ℝ))^A|
  have hc : 0 ≤ c := sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨C+c,by positivity,?_⟩
  intro X hX
  have hx : (1:ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have hl := Real.log_pos hx
  by_cases hXN : N ≤ X
  · exact (hN _ hXN).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hc) (Nat.cast_nonneg _)) (by positivity))
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ |F X * (Real.log (X:ℝ))^A| := le_abs_self _
    _ ≤ c := single_le_sum (f:=fun n : ℕ => |F n * (Real.log (n:ℝ))^A|)
      (fun _ _ => abs_nonneg _) (mem_range.mpr (lt_of_not_ge hXN))
    _ ≤ C+c := le_add_of_nonneg_left hC.le
    _ ≤ _ := le_mul_of_one_le_right (by positivity) hx.le

variable [band : Band]

theorem fixed_average (h : Central) : Frozen := by
  intro a A B ha hA hB
  obtain ⟨C,hC,hψ⟩ := large_psi (prime_intervals h) ha hA hB
  let F (n : ℕ) := totalPsi a n ((n:ℝ)^((1:ℝ)/2) * (Real.log (n:ℝ))^B)
  obtain ⟨c,hc,hc'⟩ := include_finite_part F (A:=A) hC (tendsto_natCast_atTop_atTop.eventually hψ)
  refine ⟨c,hc,?_⟩
  intro X hX
  have H := hc' X hX
  simp only [F,totalPsi,psiDisc,Nat.floor_natCast] at H
  convert H using 1 <;> congr! 20

end Conjectures.Goldbach.Maynard11over21.Single
