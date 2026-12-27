import Mathlib

theorem Conjectures.MolsTen.MinCostFlowDualCertificateBound : (∀ (n : ℕ) (f c : Fin n → Fin n → ℝ) (pi : Fin n → ℝ), (∀ i j, 0 ≤ f i j) → (∀ i j, pi j - pi i ≤ c i j) → ∑ i, ∑ j, f i j * (pi j - pi i) ≤ ∑ i, ∑ j, f i j * c i j ∧ ∑ i, ∑ j, f i j * (pi j - pi i) = (∑ j, pi j * (∑ i, f i j)) - ∑ i, pi i * (∑ j, f i j) ∧ ∑ i, ∑ j, f i j * c i j = ∑ j, ∑ i, f i j * c i j ∧ ((∀ i, (∑ j, f j i) = ∑ j, f i j) → ∑ i, ∑ j, f i j * (pi j - pi i) = 0)) := by
  intro n f c p hf h
  have eq : (∑ i, ∑ j, f i j * (p j - p i)) = (∑ j, p j * (∑ i, f i j)) - ∑ i, p i * (∑ j, f i j) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    · rw [Finset.sum_comm]
      simp_rw [mul_comm]
    · simp_rw [mul_comm]
  exact ⟨Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (h i j) (hf i j), eq, Finset.sum_comm,
    fun e => by rw [eq]; simp_rw [e]; exact sub_self _⟩
