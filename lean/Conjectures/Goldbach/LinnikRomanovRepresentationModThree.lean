import Mathlib

theorem Conjectures.Goldbach.LinnikRomanovRepresentationModThree : (∀ m p a : ℕ, Odd m → 3 ∣ m → Nat.Prime p → m = p + 2 ^ (a + 1) →
    Odd p ∧ ¬ 3 ∣ p ∧
    ((Even a ∧ p % 3 = 1) ∨ (Odd a ∧ p % 3 = 2))) := by
  rintro m p a h d _ rfl
  rw [Nat.odd_iff] at h ⊢
  rw [pow_succ] at h d
  rcases Nat.even_or_odd a with e|e
  · obtain ⟨k,t⟩ := e
    have u : 2^a % 3 = 1 := by rw [t,← two_mul,pow_mul];simpa [Nat.ModEq] using (show Nat.ModEq 3 (2^2) 1 by decide).pow k
    refine ⟨by omega,by omega,Or.inl ⟨⟨k,t⟩,by omega⟩⟩
  · obtain ⟨k,t⟩ := e
    have u : 2^a % 3 = 2 := by
      rw [t,pow_succ,pow_mul,Nat.mul_mod]
      have y : (2^2)^k % 3 = 1 := by simpa [Nat.ModEq] using (show Nat.ModEq 3 (2^2) 1 by decide).pow k
      rw [y]
    exact ⟨by omega,by omega,Or.inr ⟨⟨k,t⟩,by omega⟩⟩
