import Mathlib
import Conjectures.Goldbach.RoughShiftExceptionalSet.Part038

open ExceptionalSetResearch.RoughShift Finset
open scoped Classical

theorem Conjectures.Goldbach.RoughShiftExceptionalSet : (by
  classical
  exact
    let Good : ℕ → Prop := fun N =>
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
        (N:ℝ) * F A ≤ (6352452/1000000:ℝ) * ((A.card:ℝ) * Y)^2
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      (((Finset.Icc 4 X).filter (fun N => Even N ∧ ¬ Good N)).card:ℝ) ≤
        C * (X:ℝ)^(1/3 + ε)) := by
  intro Good ε hε
  obtain ⟨C,hc,h⟩ := broad_almost_all (θ := 1/3 + ε) (by linarith)
  refine ⟨C,hc,fun X hx => le_trans ?_ (h X hx)⟩
  apply Nat.cast_le.mpr
  apply card_le_card
  intro N hN
  obtain ⟨hn,he,hf⟩ := mem_filter.mp hN
  have hu := (mem_Icc.mp hn).2
  apply mem_filter.mpr
  refine ⟨mem_range.mpr (by omega),he,?_⟩
  intro hg
  obtain ⟨A,_,_,_,ha,hk,hb⟩ := hg
  exact hf ⟨A,ha,hk,hb⟩
