import Mathlib

theorem Conjectures.MolsTen.ColbertMaxsimScoreBound : ∀ (n : ℕ) (s : Fin n → ℝ), (∀ i, 0 ≤ s i) → (∀ i, s i ≤ 1) → 0 ≤ ∑ i, s i ∧ ∑ i, s i ≤ n ∧ (0 < n → (∑ i, s i) / n ≤ 1) ∧ ((∀ i, s i = 1) → ∑ i, s i = n) := by
  intro n s hs0 hs1
  have hle : ∑ i, s i ≤ n := by
    calc ∑ i, s i ≤ ∑ _i : Fin n, (1 : ℝ) :=
          Finset.sum_le_sum (fun i _ => hs1 i)
      _ = n := by simp
  refine ⟨Finset.sum_nonneg (fun i _ => hs0 i), hle, ?_, ?_⟩
  · intro hn
    rw [div_le_one (by exact_mod_cast hn)]
    exact hle
  · intro h1
    calc ∑ i, s i = ∑ _i : Fin n, (1 : ℝ) :=
          Finset.sum_congr rfl (fun i _ => h1 i)
      _ = n := by simp
