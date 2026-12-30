import Mathlib
open Finset

theorem Conjectures.Goldbach.FocusThreeBandUncoveredPrime : (by
  classical
  exact ∀ n : ℕ,
    let C (n : ℕ) := (Finset.range n).filter fun x => x.Prime ∧ n < 3 * x ∧ 3 * x < 2 * n ∧ 1 < n - x ∧ n < (n - x).minFac ^ 5
    let hit (n i x : ℕ) := ∃ r ∈ (n - x).primeFactors, r ^ 2 ≤ n ∧
      (if r ^ 4 ≤ n then 0 else if r ^ 3 ≤ n then 1 else 2 : ℕ) = i
    let B (n i : ℕ) := (C n).filter (hit n i)
    C n \ (B n 0 ∪ B n 1 ∪ B n 2) =
      (C n).filter (fun x => (n - x).Prime ∧ n < (n - x) ^ 2)) := by
  classical
  intro n C hit B
  ext x
  by_cases h : x ∈ C n
  · have hx : 1 < n-x := (mem_filter.mp h).2.2.2.2.1
    simp only [B, mem_sdiff, mem_union, mem_filter, h, true_and]
    constructor
    · intro a
      have g (r : ℕ) (hr : r ∈ (n-x).primeFactors) : n < r^2 := by
        by_contra! he
        apply a
        by_cases b : r^4 ≤ n
        · exact Or.inl (Or.inl ⟨r,hr,he,by simp [b]⟩)
        by_cases c : r^3 ≤ n
        · exact Or.inl (Or.inr ⟨r,hr,he,by simp [b,c]⟩)
        exact Or.inr ⟨r,hr,he,by simp [b,c]⟩
      have p : (n-x).Prime := by
        by_contra hnp
        have u := g (n-x).minFac (Nat.mem_primeFactors.mpr
          ⟨Nat.minFac_prime (by omega),Nat.minFac_dvd _,by omega⟩)
        have v := Nat.minFac_sq_le_self (by omega) hnp
        omega
      exact ⟨p,g _ (by rw [p.primeFactors]; simp)⟩
    · rintro ⟨p,lt⟩
      simp only [hit,p.primeFactors,mem_singleton,exists_eq_left,not_le.mpr lt, false_and, or_self,not_false_eq_true]
  · simp [h]
