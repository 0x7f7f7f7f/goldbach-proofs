import Mathlib

theorem Conjectures.MolsTen.BellmanContractionCertificate : ∀ (n : ℕ) (v w r : Fin n → ℝ) (γ δ : ℝ), 0 ≤ γ → γ ≤ 1 → (∀ i, |v i - w i| ≤ δ) → ∑ i, |(r i + γ * v i) - (r i + γ * w i)| = γ * ∑ i, |v i - w i| ∧ ∑ i, |(r i + γ * v i) - (r i + γ * w i)| ≤ ∑ i, |v i - w i| ∧ ∑ i, |v i - w i| ≤ n * δ ∧ (∀ i, |(r i + γ * v i) - (r i + γ * w i)| ≤ γ * δ) := by
  intro n v w r γ δ hγ0 hγ1 hδ
  have hpoint : ∀ i, |(r i + γ * v i) - (r i + γ * w i)|
      = γ * |v i - w i| := by
    intro i
    have h : (r i + γ * v i) - (r i + γ * w i) = γ * (v i - w i) := by ring
    rw [h, abs_mul, abs_of_nonneg hγ0]
  have hsum : ∑ i, |(r i + γ * v i) - (r i + γ * w i)|
      = γ * ∑ i, |v i - w i| := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => hpoint i
  refine ⟨hsum, ?_, ?_, fun i => by
    rw [hpoint i]
    exact mul_le_mul_of_nonneg_left (hδ i) hγ0⟩
  · rw [hsum]
    exact mul_le_of_le_one_left
      (Finset.sum_nonneg fun i _ => abs_nonneg _) hγ1
  · calc ∑ i, |v i - w i| ≤ ∑ _i : Fin n, δ :=
        Finset.sum_le_sum fun i _ => hδ i
      _ = n * δ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
