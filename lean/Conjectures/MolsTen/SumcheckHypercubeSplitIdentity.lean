import Mathlib

theorem Conjectures.MolsTen.SumcheckHypercubeSplitIdentity : ∀ (n : ℕ) (f : Bool → Fin n → ℝ) (M : ℝ), 0 ≤ M → (∀ b i, 0 ≤ f b i) → (∀ b i, f b i ≤ M) → ∑ p : Bool × Fin n, f p.1 p.2 = (∑ i, f true i) + (∑ i, f false i) ∧ 0 ≤ ∑ p : Bool × Fin n, f p.1 p.2 ∧ ∑ p : Bool × Fin n, f p.1 p.2 ≤ 2 * n * M := by
  intro n f M hM hf0 hfM
  have hid : ∑ p : Bool × Fin n, f p.1 p.2 =
      (∑ i, f true i) + (∑ i, f false i) := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
  have hbound : ∀ b : Bool, ∑ i, f b i ≤ n * M := by
    intro b
    calc ∑ i, f b i ≤ ∑ _i : Fin n, M :=
          Finset.sum_le_sum (fun i _ => hfM b i)
      _ = n * M := by simp
  refine ⟨hid, Finset.sum_nonneg (fun p _ => hf0 p.1 p.2), ?_⟩
  rw [hid]
  have h1 := hbound true
  have h2 := hbound false
  linarith
