import Mathlib

theorem Conjectures.MolsTen.InteriorPointDualityGapIdentity : ∀ (n : ℕ) (x s : Fin n → ℝ) (μ : ℝ), 0 < n → (∀ i, 0 ≤ x i) → (∀ i, 0 ≤ s i) → (∀ i, x i * s i = μ) → ∑ i, x i * s i = (n : ℝ) * μ ∧ 0 ≤ μ ∧ (∑ i, x i * s i) / (n : ℝ) = μ := by
  intro n x s μ hn hx hs hμ
  have hsum : ∑ i, x i * s i = (n : ℝ) * μ := by
    rw [Finset.sum_congr rfl (fun i _ => hμ i), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hμ0 : 0 ≤ μ := by
    have h := mul_nonneg (hx ⟨0, hn⟩) (hs ⟨0, hn⟩)
    rw [hμ ⟨0, hn⟩] at h
    exact h
  refine ⟨hsum, hμ0, ?_⟩
  rw [hsum]
  exact mul_div_cancel_left₀ μ
    (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn))
