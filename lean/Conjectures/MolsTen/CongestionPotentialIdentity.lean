import Mathlib

theorem Conjectures.MolsTen.CongestionPotentialIdentity : ∀ (m : ℕ) (a b : Fin m → ℝ) (n : Fin m → ℕ), ∑ i, ∑ k ∈ Finset.range (n i), (a i * ((k : ℝ) + 1) + b i) = ∑ i, (a i * ((n i : ℝ) * ((n i : ℝ) + 1) / 2) + b i * (n i : ℝ)) ∧ ∀ (A B : ℝ) (N : ℕ), ∑ k ∈ Finset.range (N + 1), (A * ((k : ℝ) + 1) + B) = ∑ k ∈ Finset.range N, (A * ((k : ℝ) + 1) + B) + (A * ((N : ℝ) + 1) + B) := by
  intro m a b n
  have hinner : ∀ (A B : ℝ) (N : ℕ),
      ∑ k ∈ Finset.range N, (A * ((k : ℝ) + 1) + B)
        = A * ((N : ℝ) * ((N : ℝ) + 1) / 2) + B * (N : ℝ) := by
    intro A B N
    induction N with
    | zero => simp
    | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast
        ring
  refine ⟨Finset.sum_congr rfl fun i _ => hinner (a i) (b i) (n i), ?_⟩
  intro A B N
  rw [Finset.sum_range_succ]
