import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Range
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Logic.Equiv.Basic

theorem Conjectures.Goldbach.GlnBlindness : (by
  classical
  exact ∀ N : ℕ, 6 ≤ N → Even N →
    ∃ (x y : ℕ → ℝ) (σ : Equiv.Perm ℕ),
      (∀ n, σ n ≤ N ↔ n ≤ N) ∧ (∀ n, y n = x (σ n)) ∧
      (∀ n, x n = 0 ∨ x n = 1) ∧ (∀ n, x n = 1 → n.Prime) ∧
      (∀ k : ℕ, (∑ n ∈ (Finset.range (N + 1)), x n ^ k) = ∑ n ∈ (Finset.range (N + 1)), y n ^ k) ∧
      (∑ n ∈ (Finset.range (N + 1)), x n * x (N-n)) = 0 ∧ (∑ n ∈ (Finset.range (N + 1)), y n * y (N-n)) = 1) := by
  intro N hN hEven
  rcases hEven with ⟨m, hm⟩
  let x : ℕ → ℝ := fun n => if n = 2 then 1 else 0
  let σ : Equiv.Perm ℕ := Equiv.swap 2 m
  let y : ℕ → ℝ := fun n => x (σ n)
  have hσ_le : ∀ n, σ n ≤ N ↔ n ≤ N := by
    intro n
    dsimp [σ]
    rw [Equiv.swap_apply_def]
    split_ifs <;> omega
  refine ⟨x, y, σ, hσ_le, fun _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    dsimp [x]
    split_ifs <;> simp
  · intro n hn
    dsimp [x] at hn
    split_ifs at hn with h
    · subst h
      exact Nat.prime_two
    · exfalso
      exact zero_ne_one hn
  · intro k
    symm
    refine Finset.sum_bij (fun n _ => σ n) ?_ ?_ ?_ ?_
    · intro n hn
      rw [Finset.mem_range] at hn ⊢
      have h1 : n ≤ N := by omega
      have h2 : σ n ≤ N := (hσ_le n).mpr h1
      omega
    · intro a _ b _ hab
      exact σ.injective hab
    · intro b hb
      refine ⟨σ.symm b, ?_, σ.apply_symm_apply b⟩
      rw [Finset.mem_range] at hb ⊢
      have h1 : σ (σ.symm b) ≤ N := by
        rw [σ.apply_symm_apply]
        omega
      have h2 : σ.symm b ≤ N := (hσ_le (σ.symm b)).mp h1
      omega
    · intro n _
      rfl
  · refine Finset.sum_eq_zero ?_
    intro n _
    by_cases h1 : n = 2
    · have h2 : N - 2 ≠ 2 := by omega
      simp [x, h1, h2]
    · simp [x, h1]
  · rw [Finset.sum_eq_single m]
    · have hsub : N - m = m := by omega
      have hσm : σ m = 2 := Equiv.swap_apply_right 2 m
      simp [y, x, hsub, hσm]
    · intro n _ hnm
      have hσn : σ n ≠ 2 := by
        intro h
        apply hnm
        exact σ.injective (h.trans (Equiv.swap_apply_right 2 m).symm)
      simp [y, x, hσn]
    · intro hm_mem
      exfalso
      apply hm_mem
      rw [Finset.mem_range]
      omega
