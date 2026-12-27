import Mathlib

theorem Conjectures.MolsTen.SpeculativeDecodingGeometricBound : ∀ (alpha : ℝ) (gamma : ℕ), 0 ≤ alpha → alpha < 1 → ∑ i ∈ Finset.range (gamma + 1), alpha ^ i = (alpha ^ (gamma + 1) - 1) / (alpha - 1) ∧ 1 ≤ ∑ i ∈ Finset.range (gamma + 1), alpha ^ i ∧ ∑ i ∈ Finset.range (gamma + 1), alpha ^ i ≤ gamma + 1 := by
  intro alpha gamma h0 h1
  refine ⟨geom_sum_eq (ne_of_lt h1) (gamma + 1), ?_, ?_⟩
  · have hterm : alpha ^ 0 ≤
        ∑ i ∈ Finset.range (gamma + 1), alpha ^ i :=
      Finset.single_le_sum (fun i _ => pow_nonneg h0 i)
        (Finset.mem_range.mpr (Nat.succ_pos gamma))
    simpa using hterm
  · calc ∑ i ∈ Finset.range (gamma + 1), alpha ^ i
        ≤ ∑ _i ∈ Finset.range (gamma + 1), (1 : ℝ) :=
          Finset.sum_le_sum (fun i _ =>
            pow_le_one₀ h0 (le_of_lt h1))
      _ = gamma + 1 := by simp
