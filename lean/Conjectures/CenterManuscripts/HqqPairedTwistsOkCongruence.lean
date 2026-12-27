import Mathlib

theorem Conjectures.CenterManuscripts.HqqPairedTwistsOkCongruence : (let ok := fun (j k : ℕ) => 0 < j ∧ 0 < k ∧ Squarefree j ∧ Squarefree k ∧ Nat.Coprime j k ∧ j % 8=7 ∧ k % 8=1 ∧ (∀ p : ℕ, Nat.Prime p → p ∣ j → IsSquare (k : ZMod p)) ∧ (∀ p : ℕ, Nat.Prime p → p ∣ k → IsSquare (j : ZMod p)); ∀ j k : ℕ, ok j k → 7 ≤ j ∧ j % 2 = 1 ∧ k % 2 = 1 ∧ (j * k) % 8 = 7 ∧ (j + k) % 8 = 0 ∧ j ≠ k) := by
  intro ok j k h
  obtain ⟨_, _, _, _, _, hj, hk, _, _⟩ := h
  rw [Nat.mul_mod j k 8, Nat.add_mod j k 8, hj, hk]
  omega
