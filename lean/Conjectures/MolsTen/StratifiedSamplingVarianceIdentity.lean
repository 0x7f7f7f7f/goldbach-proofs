import Mathlib

theorem Conjectures.MolsTen.StratifiedSamplingVarianceIdentity : ∀ (n : ℕ) (w m s : Fin n → ℝ) (μ : ℝ), ∑ i, w i = 1 → μ = ∑ i, w i * m i → ∑ i, w i * (s i + (m i - μ) ^ 2) = ∑ i, w i * s i + ∑ i, w i * (m i - μ) ^ 2 ∧ ∑ i, w i * (m i - μ) = 0 ∧ ∑ i, w i * (m i - μ) ^ 2 = ∑ i, w i * (m i) ^ 2 - μ ^ 2 := by
  intro n w m s μ hw hμ
  have hwm : ∑ i, w i * μ = μ := by
    rw [← Finset.sum_mul, hw, one_mul]
  have hdev : ∑ i, w i * (m i - μ) = 0 := by
    calc ∑ i, w i * (m i - μ) = ∑ i, (w i * m i - w i * μ) :=
          Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [Finset.sum_sub_distrib, ← hμ, hwm, sub_self]
  refine ⟨Finset.sum_congr rfl (fun i _ => by ring) |>.trans
      (Finset.sum_add_distrib), hdev, ?_⟩
  calc ∑ i, w i * (m i - μ) ^ 2
      = ∑ i, (w i * (m i) ^ 2 - 2 * μ * (w i * m i) + μ ^ 2 * w i) :=
        Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ i, w i * (m i) ^ 2 - μ ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum, ← hμ, hw]
        ring
