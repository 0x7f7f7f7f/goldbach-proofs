import Mathlib

theorem Conjectures.CenterManuscripts.HushedPrimeSupports : (let ok := fun (j k : ℕ) => 0 < j ∧ 0 < k ∧ Squarefree j ∧ Squarefree k ∧ Nat.Coprime j k ∧ j % 8 = 7 ∧ k % 8 = 1 ∧ (∀ p : ℕ, Nat.Prime p → p ∣ j → IsSquare (k : ZMod p)) ∧ (∀ p : ℕ, Nat.Prime p → p ∣ k → IsSquare (j : ZMod p)); ∀ j k : ℕ, ok j k → (∃ p : ℕ, Nat.Prime p ∧ p ∣ j ∧ ¬ p ∣ k ∧ p ≠ 2) ∧ (∀ p : ℕ, Nat.Prime p → p ∣ j → ¬ p ∣ k ∧ p ≠ 2 ∧ ¬ p ∣ 8) ∧ (∀ p : ℕ, Nat.Prime p → p ∣ k → ¬ p ∣ j ∧ p ≠ 2 ∧ ¬ p ∣ 8) ∧ (k = 1 ∨ ∃ p : ℕ, Nat.Prime p ∧ p ∣ k ∧ ¬ p ∣ j ∧ p ≠ 2)) := by
  intro ok j k h
  obtain ⟨hj, hk, -, -, hcop, hj8, hk8, -, -⟩ :
      0 < j ∧ 0 < k ∧ Squarefree j ∧ Squarefree k ∧ Nat.Coprime j k ∧ j % 8 = 7 ∧ k % 8 = 1 ∧ (∀ p : ℕ, Nat.Prime p → p ∣ j → IsSquare (k : ZMod p)) ∧ (∀ p : ℕ, Nat.Prime p → p ∣ k → IsSquare (j : ZMod p)) := h
  have hsep : ∀ p : ℕ, Nat.Prime p → p ∣ j → ¬ p ∣ k ∧ p ≠ 2 ∧ ¬ p ∣ 8 := by
    intro p hp hpj
    refine ⟨?_, ?_, ?_⟩
    · intro hpk
      have hdvd : p ∣ Nat.gcd j k := Nat.dvd_gcd hpj hpk
      have hg : Nat.gcd j k = 1 := hcop
      rw [hg] at hdvd
      exact hp.ne_one (Nat.dvd_one.mp hdvd)
    · rintro rfl
      omega
    · intro hp8
      have hpow : p ∣ 2 ^ 3 := by simpa using hp8
      have h2 : p ∣ 2 := hp.dvd_of_dvd_pow hpow
      have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
      subst hp2
      omega
  have hsep' : ∀ p : ℕ, Nat.Prime p → p ∣ k → ¬ p ∣ j ∧ p ≠ 2 ∧ ¬ p ∣ 8 := by
    intro p hp hpk
    refine ⟨?_, ?_, ?_⟩
    · intro hpj
      have hdvd : p ∣ Nat.gcd j k := Nat.dvd_gcd hpj hpk
      have hg : Nat.gcd j k = 1 := hcop
      rw [hg] at hdvd
      exact hp.ne_one (Nat.dvd_one.mp hdvd)
    · rintro rfl
      omega
    · intro hp8
      have hpow : p ∣ 2 ^ 3 := by simpa using hp8
      have h2 : p ∣ 2 := hp.dvd_of_dvd_pow hpow
      have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2
      subst hp2
      omega
  obtain ⟨p, hp, hpj⟩ := Nat.exists_prime_and_dvd (show j ≠ 1 by omega)
  refine ⟨⟨p, hp, hpj, (hsep p hp hpj).1, (hsep p hp hpj).2.1⟩, hsep, hsep', ?_⟩
  by_cases hk1 : k = 1
  · exact Or.inl hk1
  · obtain ⟨q, hq, hqk⟩ := Nat.exists_prime_and_dvd hk1
    exact Or.inr ⟨q, hq, hqk, (hsep' q hq hqk).1, (hsep' q hq hqk).2.1⟩
