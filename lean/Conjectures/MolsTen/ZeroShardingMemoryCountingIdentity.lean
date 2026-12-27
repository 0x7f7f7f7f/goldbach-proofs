import Mathlib

theorem Conjectures.MolsTen.ZeroShardingMemoryCountingIdentity : ∀ (P : ℝ) (N : ℕ), 0 ≤ P → 0 < N → N * (P / N) = P ∧ P / N ≤ P ∧ ∑ _i : Fin N, P / N = P ∧ (1 : ℝ) / N ≤ 1 ∧ (N = 1 → P / N = P) := by
  intro P N hP hN
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨mul_div_cancel₀ P (ne_of_gt hNR), ?_, ?_, by
    rw [div_le_one hNR]
    exact_mod_cast hN, fun h => by rw [h]; simp⟩
  · rw [div_le_iff₀ hNR]
    nlinarith [hP, show (1 : ℝ) ≤ N by exact_mod_cast hN]
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ P (ne_of_gt hNR)]
