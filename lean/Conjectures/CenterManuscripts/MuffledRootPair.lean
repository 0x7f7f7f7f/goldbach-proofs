import Mathlib

theorem Conjectures.CenterManuscripts.MuffledRootPair : (let ok := fun (j k : ℕ) => 0 < j ∧ 0 < k ∧ Squarefree j ∧ Squarefree k ∧ Nat.Coprime j k ∧ j % 8 = 7 ∧ k % 8 = 1 ∧ (∀ p : ℕ, Nat.Prime p → p ∣ j → IsSquare (k : ZMod p)) ∧ (∀ p : ℕ, Nat.Prime p → p ∣ k → IsSquare (j : ZMod p)); ∀ j k : ℕ, ok j k → (∀ p : ℕ, Nat.Prime p → p ∣ j → ∃ a : ℕ, 0 < a ∧ a < p ∧ ¬ p ∣ a ∧ a ^ 2 % p = k % p ∧ (p - a) ^ 2 % p = k % p ∧ a ≠ p - a) ∧ (∀ p : ℕ, Nat.Prime p → p ∣ k → ∃ a : ℕ, 0 < a ∧ a < p ∧ ¬ p ∣ a ∧ a ^ 2 % p = j % p ∧ (p - a) ^ 2 % p = j % p ∧ a ≠ p - a)) := by
  intro ok j k h
  obtain ⟨hj, hk, -, -, hcop, hj8, hk8, hsqj, hsqk⟩ :
      0 < j ∧ 0 < k ∧ Squarefree j ∧ Squarefree k ∧ Nat.Coprime j k ∧ j % 8 = 7 ∧ k % 8 = 1 ∧ (∀ p : ℕ, Nat.Prime p → p ∣ j → IsSquare (k : ZMod p)) ∧ (∀ p : ℕ, Nat.Prime p → p ∣ k → IsSquare (j : ZMod p)) := h
  have key : ∀ p m : ℕ, Nat.Prime p → p ≠ 2 → ¬ p ∣ m → IsSquare (m : ZMod p) →
      ∃ a : ℕ, 0 < a ∧ a < p ∧ ¬ p ∣ a ∧ a ^ 2 % p = m % p ∧ (p - a) ^ 2 % p = m % p ∧ a ≠ p - a := by
    intro p m hp hp2 hpm hsq
    obtain ⟨r, hr⟩ := hsq
    haveI : NeZero p := ⟨hp.pos.ne'⟩
    have hcast : ((r.val : ℕ) : ZMod p) = r := by simp
    have hpa : ¬ p ∣ r.val := by
      intro hdvd
      obtain ⟨c, hc⟩ := hdvd
      have hr0 : r = 0 := by
        rw [← hcast, hc]
        push_cast
        simp
      apply hpm
      have hm0 : ((m : ℕ) : ZMod p) = ((0 : ℕ) : ZMod p) := by
        rw [hr, hr0]
        simp
      have hmod : m % p = 0 % p := (ZMod.natCast_eq_natCast_iff m 0 p).mp hm0
      exact Nat.dvd_of_mod_eq_zero (by simpa using hmod)
    have hapos : 0 < r.val := Nat.pos_of_ne_zero (fun h0 => hpa (h0.symm ▸ dvd_zero p))
    have halt : r.val < p := r.val_lt
    have hrr : r ^ 2 = ((m : ℕ) : ZMod p) := by rw [pow_two, ← hr]
    have hsq1 : r.val ^ 2 % p = m % p := by
      have he : ((r.val ^ 2 : ℕ) : ZMod p) = ((m : ℕ) : ZMod p) := by
        push_cast
        rw [hcast]
        exact hrr
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mp he
    have hsq2 : (p - r.val) ^ 2 % p = m % p := by
      have he : (((p - r.val) ^ 2 : ℕ) : ZMod p) = ((m : ℕ) : ZMod p) := by
        rw [Nat.cast_pow, Nat.cast_sub halt.le, ZMod.natCast_self, zero_sub, hcast, ← hrr]
        ring
      exact (ZMod.natCast_eq_natCast_iff _ _ _).mp he
    obtain ⟨t, ht⟩ := hp.odd_of_ne_two hp2
    exact ⟨r.val, hapos, halt, hpa, hsq1, hsq2, by omega⟩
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
