import Mathlib

theorem Conjectures.MolsTen.SuffixArrayCountingBound : ∀ (n suffixes pairs : ℕ), suffixes = n → pairs = n * (n - 1) / 2 → suffixes ≤ n + 1 ∧ 2 * pairs ≤ n * n ∧ (n = 0 → pairs = 0) ∧ (n = 1 → pairs = 0) := by
  intro n suffixes pairs hs hp
  refine ⟨by omega, ?_, fun h => by rw [hp, h], fun h => by rw [hp, h]⟩
  rw [hp]
  have h1 : 2 * (n * (n - 1) / 2) ≤ n * (n - 1) :=
    Nat.mul_div_le _ _
  have h2 : n * (n - 1) ≤ n * n :=
    Nat.mul_le_mul_left n (Nat.sub_le n 1)
  omega
