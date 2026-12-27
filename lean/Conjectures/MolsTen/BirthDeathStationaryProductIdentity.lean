import Mathlib

theorem Conjectures.MolsTen.BirthDeathStationaryProductIdentity : (∀ (n : ℕ), ∏ i ∈ Finset.range n, ((i + 2 : ℝ) / (i + 1 : ℝ)) = n + 1 ∧ ∏ i ∈ Finset.range n, ((i + 1 : ℝ) / (i + 2 : ℝ)) = 1 / (n + 1) ∧ (∏ i ∈ Finset.range n, ((i + 2 : ℝ) / (i + 1 : ℝ))) * ∏ i ∈ Finset.range n, ((i + 1 : ℝ) / (i + 2 : ℝ)) = 1 ∧ 1 ≤ ∏ i ∈ Finset.range n, ((i + 2 : ℝ) / (i + 1 : ℝ))) := by
  intro n
  have h1 (k : ℕ) : ∏ i∈Finset.range k, ((i+2:ℝ)/(i+1:ℝ)) = k+1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ,ih,Nat.cast_succ]
      field_simp
      <;> ring
  have h2 (k : ℕ) : ∏ i∈Finset.range k, ((i+1:ℝ)/(i+2:ℝ)) = 1/(k+1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ,ih,Nat.cast_succ]
      field_simp
      <;> ring
  rw [h1,h2]
  refine ⟨rfl,rfl,?_,by linarith [Nat.cast_nonneg (α := ℝ) n]⟩
  field_simp
