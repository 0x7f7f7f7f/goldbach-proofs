import Mathlib

theorem Conjectures.MolsTen.MonteCarloTreeSearchVisitCountIdentity : (∀ (k : ℕ) (v : Fin k → ℝ) (V M : ℝ), (∀ t, 0 ≤ v t) → ∑ t, v t = V → (∀ t, v t ≤ M) → ∑ t, v t = V ∧ V ≤ k * M ∧ (∀ t, v t ≤ V) ∧ ∑ t, (M - v t) = k * M - V) := by
  intro k v V M h e u
  subst V
  exact ⟨rfl, by simpa using Finset.sum_le_sum (s := Finset.univ) (fun t _ => u t),
    fun t => Finset.single_le_sum (fun i _ => h i) (Finset.mem_univ t),
    by simp [Finset.sum_sub_distrib]⟩
