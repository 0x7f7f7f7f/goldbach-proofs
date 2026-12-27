import Mathlib

theorem Conjectures.MolsTen.HaarWaveletCoefficientIdentity : ∀ (a b s d : ℝ), s = (a + b) / 2 → d = (a - b) / 2 → s ^ 2 + d ^ 2 = (a ^ 2 + b ^ 2) / 2 ∧ s + d = a ∧ s - d = b ∧ 0 ≤ s ^ 2 + d ^ 2 ∧ (a = b → d = 0) := by
  intro a b s d hs hd
  refine ⟨by rw [hs, hd]; ring, by rw [hs, hd]; ring,
    by rw [hs, hd]; ring, by positivity, fun h => by rw [hd, h]; ring⟩
