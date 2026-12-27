import Mathlib
import Conjectures.Cuts.Refute138f391adec347e131e024a8.Complete

theorem Conjectures.Cuts.Refute138f391adec347e131e024a8 : ¬ ((∀ a : ℕ, a > 1 → ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, n > N → ∃ k : ℕ, 2 < k ∧ k + 2 < n ∧ Nat.Prime (a ^ Nat.totient k + a ^ (Nat.totient (n - k) / 2) - 1)) ∧
(∀ a : ℕ, a ∈ ([2, 3, 4, 5, 6, 8] : List ℕ) → ∀ n : ℕ, n > 5 → ∃ k : ℕ, 2 < k ∧ k + 2 < n ∧ Nat.Prime (a ^ Nat.totient k + a ^ (Nat.totient (n - k) / 2) - 1)) ∧
(∀ n : ℕ, n > 17 → ∃ k : ℕ, 2 < k ∧ k + 2 < n ∧ Nat.Prime (7 ^ Nat.totient k + 7 ^ (Nat.totient (n - k) / 2) - 1))) := by
  intro h
  obtain ⟨k, hk, hn, hp⟩ := h.2.1 8 (by decide) 35408 (by decide)
  exact Sun35408.complete k (by omega) (by omega) hp
