import Mathlib

theorem Conjectures.CenterManuscripts.HqqQuietResidues : (let ok := fun (j k : ℕ) => 0 < j ∧ 0 < k ∧ Squarefree j ∧ Squarefree k ∧ Nat.Coprime j k ∧ j % 8 = 7 ∧ k % 8 = 1 ∧ (∀ p : ℕ, Nat.Prime p → p ∣ j → IsSquare (k : ZMod p)) ∧ (∀ p : ℕ, Nat.Prime p → p ∣ k → IsSquare (j : ZMod p)); ∀ j k : ℕ, ok j k → Nat.Coprime j 8 ∧ Nat.Coprime k 8 ∧ Nat.Coprime (j * k) 8 ∧ 7 ≤ j * k ∧ (k = 1 ∨ 9 ≤ k)) := by
  intro ok j k h
  obtain ⟨hj, hk, -, -, -, hj8, hk8, -, -⟩ :
      0 < j ∧ 0 < k ∧ Squarefree j ∧ Squarefree k ∧ Nat.Coprime j k ∧ j % 8 = 7 ∧ k % 8 = 1 ∧ (∀ p : ℕ, Nat.Prime p → p ∣ j → IsSquare (k : ZMod p)) ∧ (∀ p : ℕ, Nat.Prime p → p ∣ k → IsSquare (j : ZMod p)) := h
  have hcop : ∀ m : ℕ, m % 8 = 7 ∨ m % 8 = 1 → Nat.Coprime m 8 := by
    intro m hm
    have h2 : Nat.Coprime m 2 := by
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
      omega
    have h8 : (8 : ℕ) = 2 ^ 3 := rfl
    rw [h8, Nat.coprime_pow_right_iff (by norm_num)]
    exact h2
  have cj := hcop j (Or.inl hj8)
  have ck := hcop k (Or.inr hk8)
  refine ⟨cj, ck, ?_, ?_, by omega⟩
  · exact Nat.coprime_mul_iff_left.mpr ⟨cj, ck⟩
  · have hj7 : 7 ≤ j := by omega
    have hmul := Nat.mul_le_mul hj7 hk
    simpa using hmul
