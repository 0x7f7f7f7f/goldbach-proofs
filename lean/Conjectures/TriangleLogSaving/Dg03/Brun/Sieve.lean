import Conjectures.TriangleLogSaving.Dg03.Brun.Level
import Conjectures.Goldbach.FixedEvenBlockBonferroniBracketsAndLevel

namespace Dg03.Brun
noncomputable section
open Finset

def sift (P : Finset ℕ) (C : Finset ℤ) (x : ℤ) : ℝ :=
  ∏ p ∈ P, (1 - hit C x p)

def model (P : Finset ℕ) (C : Finset ℤ) : ℝ :=
  ∏ p ∈ P, (1 - density C p)

open CyanBonferroni738 in
/-- Apply the even Bonferroni bracket from FixedEvenBlockBonferroniBracketsAndLevel
both on the interval and in the independent model. -/
lemma sieve_error (C : Finset ℤ) (P : Finset ℕ) (a : ℤ) (n : ℕ)
    {z : ℕ} (hz : 1 ≤ z) (hP : ∀ p ∈ P, Nat.Prime p ∧ p ≤ z) (k : ℕ) :
    |(∑ x ∈ Ico a (a + n), sift P C x) - (n : ℝ) * model P C| ≤
      2 * (z : ℝ)^(2 * (2*k+1)) + (n : ℝ) * (W P ^ (2 * C.card) / 2^(2*k+1)) := by
  let J := Ico a (a + n)
  let D := 2 * k + 1
  let E := (z : ℝ) ^ (2 * D)
  let T := W P ^ (2 * C.card) / (2:ℝ)^D
  let A := P.powerset.filter (fun S => S.card ≤ 2*k)
  let layer := fun b : ℕ → ℝ => ∑ S ∈ P.powersetCard D, ∏ p ∈ S, b p
  have eT : |(∑ x ∈ J, trunc (hit C x) P (2*k)) - (n : ℝ) * trunc (density C) P (2*k)| ≤ E :=
    level_error C a n hz A
      (fun _ hS p hp => hP p (mem_powerset.mp (mem_filter.mp hS).1 hp))
      (fun _ hS => (mem_filter.mp hS).2.trans (Nat.le_succ _))
      (fun S => (-1:ℝ)^S.card) (by intro S; simp)
  have eL : |(∑ x ∈ J, layer (hit C x)) - (n : ℝ) * layer (density C)| ≤ E := by
    have h := level_error (D := D) C a n hz (P.powersetCard D)
      (fun _ hS p hp => hP p ((mem_powersetCard.mp hS).1 hp))
      (fun _ hS => (mem_powersetCard.mp hS).2.le) (fun _ => 1) (by simp)
    simpa only [one_mul] using h
  have s₀ : 0 ≤ (∑ x ∈ J, trunc (hit C x) P (2*k)) - ∑ x ∈ J, sift P C x := by
    rw [← sum_sub_distrib]
    exact sum_nonneg fun x _ => (step (hit C x) P (fun p _ => hit_mem C x p) k).1
  have s₁ : (∑ x ∈ J, trunc (hit C x) P (2*k)) - (∑ x ∈ J, sift P C x) ≤
      ∑ x ∈ J, layer (hit C x) := by
    rw [← sum_sub_distrib]
    exact sum_le_sum fun x _ => (step (hit C x) P (fun p _ => hit_mem C x p) k).2
  have hstep := step (density C) P (fun p hp => density_mem C (hP p hp).1) k
  have m₀ : 0 ≤ trunc (density C) P (2*k) - model P C := hstep.1
  have m₁ : trunc (density C) P (2*k) - model P C ≤ layer (density C) := hstep.2
  have m₂ : layer (density C) ≤ T := tail_bound C P (fun p hp => (hP p hp).1) D
  have hn := Nat.cast_nonneg (α := ℝ) n
  have he : 0 ≤ E := by unfold E; positivity
  change |(∑ x ∈ J, sift P C x) - (n : ℝ) * model P C| ≤ 2 * E + (n : ℝ) * T
  rw [abs_sub_le_iff]
  constructor
  · linarith only [s₀, he, (abs_sub_le_iff.mp eT).1,
      mul_le_mul_of_nonneg_left (m₁.trans m₂) hn]
  · linarith only [s₁, (abs_sub_le_iff.mp eT).2, (abs_sub_le_iff.mp eL).1,
      mul_nonneg hn m₀, mul_le_mul_of_nonneg_left m₂ hn]

end
end Dg03.Brun
