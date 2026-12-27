import Mathlib

theorem Conjectures.MolsTen.BeamSearchCandidateCountingBound : ∀ (B V kept cand : ℕ), 0 < B → 0 < V → kept ≤ B → cand = B * V → B ≤ cand ∧ kept ≤ cand ∧ kept * V ≤ cand ∧ cand = V * B := by
  intro B V kept cand hB hV hkept hcand
  refine ⟨?_, ?_, ?_, by rw [hcand]; ring⟩
  · rw [hcand]; exact Nat.le_mul_of_pos_right B hV
  · have h1 : B ≤ cand := by
      rw [hcand]; exact Nat.le_mul_of_pos_right B hV
    omega
  · rw [hcand]; exact Nat.mul_le_mul_right V hkept
