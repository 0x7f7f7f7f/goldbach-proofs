import Mathlib

theorem Conjectures.MolsTen.PagedAttentionBlockCountingBound : ∀ (n B q r : ℕ), 0 < B → n = q * B + r → r < B → q * B ≤ n ∧ n ≤ (q + 1) * B ∧ (q + 1) * B = n + (B - r) ∧ (q + 1) * B ≤ n + B ∧ (r = 0 → n = q * B) := by
  intro n B q r hB hn hr
  have hexp : (q + 1) * B = q * B + B := by ring
  refine ⟨by omega, by omega, by omega, by omega,
    fun h => by rw [hn, h]; simp⟩
