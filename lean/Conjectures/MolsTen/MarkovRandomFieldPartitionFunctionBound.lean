import Mathlib

theorem Conjectures.MolsTen.MarkovRandomFieldPartitionFunctionBound : ∀ (n : ℕ) (w : Bool → Fin n → ℝ) (M : ℝ), 0 ≤ M → (∀ b i, 0 ≤ w b i) → (∀ b i, w b i ≤ M) → ∑ p : Bool × Fin n, w p.1 p.2 = (∑ i, w true i) + ∑ i, w false i ∧ 0 ≤ ∑ p : Bool × Fin n, w p.1 p.2 ∧ ∑ p : Bool × Fin n, w p.1 p.2 ≤ 2 * n * M ∧ (0 < ∑ p : Bool × Fin n, w p.1 p.2 → ∑ p : Bool × Fin n, w p.1 p.2 / (∑ q : Bool × Fin n, w q.1 q.2) = 1) := by
  intro n w M hM hw0 hwM
  have hid : ∑ p : Bool × Fin n, w p.1 p.2 =
      (∑ i, w true i) + ∑ i, w false i := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
  have hbound : ∀ b : Bool, ∑ i, w b i ≤ n * M := by
    intro b
    calc ∑ i, w b i ≤ ∑ _i : Fin n, M :=
          Finset.sum_le_sum (fun i _ => hwM b i)
      _ = n * M := by simp
  refine ⟨hid, Finset.sum_nonneg (fun p _ => hw0 p.1 p.2), ?_, ?_⟩
  · rw [hid]
    have h1 := hbound true
    have h2 := hbound false
    have hn : (0 : ℝ) ≤ n := by positivity
    linarith [mul_nonneg hn hM]
  · intro hpos
    rw [← Finset.sum_div]
    exact div_self (ne_of_gt hpos)
