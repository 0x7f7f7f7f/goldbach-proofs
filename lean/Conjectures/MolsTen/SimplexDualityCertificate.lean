import Mathlib

theorem Conjectures.MolsTen.SimplexDualityCertificate : ∀ (m n : ℕ) (A : Fin m → Fin n → ℝ) (x : Fin n → ℝ) (y : Fin m → ℝ) (b : Fin m → ℝ) (c : Fin n → ℝ), (∀ j, 0 ≤ x j) → (∀ i, 0 ≤ y i) → (∀ i, ∑ j, A i j * x j ≤ b i) → (∀ j, c j ≤ ∑ i, y i * A i j) → ∑ j, c j * x j ≤ ∑ i, b i * y i ∧ ∑ j, (∑ i, y i * A i j) * x j = ∑ i, y i * ∑ j, A i j * x j ∧ ∑ j, c j * x j ≤ ∑ j, (∑ i, y i * A i j) * x j := by
  intro m n A x y b c hx hy hprimal hdual
  have hswap : ∑ j, (∑ i, y i * A i j) * x j
      = ∑ i, y i * ∑ j, A i j * x j := by
    have step1 : ∀ j : Fin n, (∑ i, y i * A i j) * x j
        = ∑ i, y i * (A i j * x j) := by
      intro j
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [Finset.sum_congr rfl (fun j _ => step1 j), Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
  have hleft : ∑ j, c j * x j ≤ ∑ j, (∑ i, y i * A i j) * x j :=
    Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (hdual j) (hx j)
  have hright : ∑ i, y i * ∑ j, A i j * x j ≤ ∑ i, b i * y i := by
    apply Finset.sum_le_sum
    intro i _
    have h := mul_le_mul_of_nonneg_left (hprimal i) (hy i)
    rw [mul_comm (b i) (y i)]
    exact h
  exact ⟨le_trans hleft (by rw [hswap]; exact hright), hswap, hleft⟩
