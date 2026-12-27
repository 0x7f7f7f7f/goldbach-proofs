import Mathlib

theorem Conjectures.MolsTen.FlashAttentionOnlineSoftmaxRescalingIdentity : ∀ (n : ℕ) (x : Fin n → ℝ) (m c : ℝ), 0 < n → ∑ i, Real.exp (x i - m) = Real.exp c * ∑ i, Real.exp (x i - (m + c)) ∧ 0 < ∑ i, Real.exp (x i - m) ∧ ∑ i, Real.exp (x i - m) / ∑ j, Real.exp (x j - m) = 1 ∧ (∀ i, 0 < Real.exp (x i - m) / ∑ j, Real.exp (x j - m)) := by
  intro n x m c hn
  have hpos : 0 < ∑ i, Real.exp (x i - m) :=
    Finset.sum_pos (fun i _ => Real.exp_pos _) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hrescale : ∑ i, Real.exp (x i - m)
      = Real.exp c * ∑ i, Real.exp (x i - (m + c)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [← Real.exp_add]
      congr 1
      ring
  refine ⟨hrescale, hpos, ?_, fun i => div_pos (Real.exp_pos _) hpos⟩
  rw [← Finset.sum_div]
  exact div_self (ne_of_gt hpos)
