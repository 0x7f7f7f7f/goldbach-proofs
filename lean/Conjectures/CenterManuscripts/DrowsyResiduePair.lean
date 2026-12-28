import Mathlib

theorem Conjectures.CenterManuscripts.DrowsyResiduePair : (let ok := fun (j k : ℕ) => 0 < j ∧ 0 < k ∧ Squarefree j ∧ Squarefree k ∧ Nat.Coprime j k ∧ j % 8 = 7 ∧ k % 8 = 1 ∧ (∀ p : ℕ, Nat.Prime p → p ∣ j → IsSquare (k : ZMod p)) ∧ (∀ p : ℕ, Nat.Prime p → p ∣ k → IsSquare (j : ZMod p)); ∀ j k : ℕ, ok j k → (∀ p : ℕ, Nat.Prime p → p ∣ j → k ^ ((p - 1) / 2) % p = 1 % p ∧ ¬ p ∣ k) ∧ (∀ p : ℕ, Nat.Prime p → p ∣ k → j ^ ((p - 1) / 2) % p = 1 % p ∧ ¬ p ∣ j)) := by
  intro ok j k h
  obtain ⟨hj, hk, -, -, hcop, hj8, hk8, hsqj, hsqk⟩ :
      0 < j ∧ 0 < k ∧ Squarefree j ∧ Squarefree k ∧ Nat.Coprime j k ∧ j % 8 = 7 ∧ k % 8 = 1 ∧ (∀ p : ℕ, Nat.Prime p → p ∣ j → IsSquare (k : ZMod p)) ∧ (∀ p : ℕ, Nat.Prime p → p ∣ k → IsSquare (j : ZMod p)) := h
  have key : ∀ p m : ℕ, Nat.Prime p → p ≠ 2 → ¬ p ∣ m → IsSquare (m : ZMod p) →
      m ^ ((p - 1) / 2) % p = 1 % p ∧ ¬ p ∣ m := by
    intro p m hp hp2 hpm hsq
    obtain ⟨r, hr⟩ := hsq
    haveI : Fact p.Prime := ⟨hp⟩
    have hr0 : r ≠ 0 := by
      intro hr0
      apply hpm
      have hm0 : ((m : ℕ) : ZMod p) = ((0 : ℕ) : ZMod p) := by
        rw [hr, hr0]
        simp
      have hmod : m % p = 0 % p := (ZMod.natCast_eq_natCast_iff m 0 p).mp hm0
      exact Nat.dvd_of_mod_eq_zero (by simpa using hmod)
    obtain ⟨t, ht⟩ := hp.odd_of_ne_two hp2
    have h1 : ((m : ℕ) : ZMod p) ^ ((p - 1) / 2) = 1 := by
      have he : ((m : ℕ) : ZMod p) ^ ((p - 1) / 2) = r ^ (p - 1) := by
        rw [hr, ← pow_two, ← pow_mul]
        congr 1
        omega
      rw [he]
      exact ZMod.pow_card_sub_one_eq_one hr0
    refine ⟨?_, hpm⟩
    have he2 : ((m ^ ((p - 1) / 2) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      push_cast
      exact h1
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mp he2
  have hsep : ∀ p : ℕ, Nat.Prime p → p ∣ j → ¬ p ∣ k ∧ p ≠ 2 := by
    intro p hp hpj
    refine ⟨?_, ?_⟩
    · intro hpk
      have hdvd : p ∣ Nat.gcd j k := Nat.dvd_gcd hpj hpk
      have hg : Nat.gcd j k = 1 := hcop
      rw [hg] at hdvd
      exact hp.ne_one (Nat.dvd_one.mp hdvd)
    · rintro rfl
      omega
  have hsep' : ∀ p : ℕ, Nat.Prime p → p ∣ k → ¬ p ∣ j ∧ p ≠ 2 := by
    intro p hp hpk
    refine ⟨?_, ?_⟩
    · intro hpj
      have hdvd : p ∣ Nat.gcd j k := Nat.dvd_gcd hpj hpk
      have hg : Nat.gcd j k = 1 := hcop
      rw [hg] at hdvd
      exact hp.ne_one (Nat.dvd_one.mp hdvd)
    · rintro rfl
      omega
  exact ⟨fun p hp hpj => key p k hp (hsep p hp hpj).2 (hsep p hp hpj).1 (hsqj p hp hpj),
    fun p hp hpk => key p j hp (hsep' p hp hpk).2 (hsep' p hp hpk).1 (hsqk p hp hpk)⟩
