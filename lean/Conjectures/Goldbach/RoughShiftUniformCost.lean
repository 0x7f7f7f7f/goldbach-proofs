import Mathlib
import Conjectures.Goldbach.RoughShiftUniformCost.Part034

open UniformCostResearch.RoughShift Finset
open scoped Classical

theorem Conjectures.Goldbach.RoughShiftUniformCost : (by
  classical
  exact ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
    let L := Real.log (N:ℝ)
    let Y := 2 * (∏' p : Nat.Primes, if 2 < p.1 then
      1-1/((p.1:ℝ)-1)^2 else 1) *
      (∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)) *
      (N:ℝ)/L^2
    let z := (N:ℝ) ^ (50/309:ℝ)
    let R : Finset ℕ := (Finset.Ico 2 N).filter (fun n : ℕ => ∀ p : ℕ, p ∈ n.primeFactors → z ≤ (p:ℝ))
    let B := R.filter (fun n => ¬ n.Prime ∧ (N-n).Prime)
    let F := fun (A : Finset ℕ) =>
      ∑ a ∈ A, ∑ b ∈ A.erase a,
        (((B ×ˢ B).filter (fun uv => uv.1 + a = uv.2 + b)).card : ℝ)
    ∃ A : Finset ℕ, (∀ a ∈ A, 100 * a ≤ N) ∧
      10 * (N:ℝ) ≤ (A.card:ℝ) * Y ∧
      (N:ℝ) * F A ≤ (13497675/1000000:ℝ) * ((A.card:ℝ) * Y)^2) := by
  obtain ⟨M, hM, h⟩ := raised_search
  refine ⟨M,hM,?_⟩
  intro N hn he
  obtain ⟨A,_,_,_,ha,hk,hc⟩ := h N hn he _ (bad_subset N)
  exact ⟨A,ha,hk,hc⟩
